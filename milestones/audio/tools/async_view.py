#!/usr/bin/env python3
"""Render archived asynchronous clock simulations as an offline explorer."""
import argparse
import csv
import json
import math
from pathlib import Path

RESULTS = Path(__file__).resolve().parents[1] / "results"


FIELDS = ("time_s", "fill", "min_fill", "max_fill", "filtered_fill", "true_ppm",
          "command_ppm", "underruns", "overruns", "concealed", "discarded", "state", "jitter_us")


def measurements():
    """Validate the trace and store each record without repeating field names."""
    scenarios = {}
    with (RESULTS / "async.csv").open(newline="", encoding="utf-8") as source:
        for line, row in enumerate(csv.DictReader(source), 2):
            name = row["case"]
            if not name or not name.replace("_", "").replace("-", "").isalnum():
                raise ValueError(f"Invalid scenario name on line {line}")
            entry = scenarios.setdefault(name, {"name": name, "target": int(row["target"]),
                                                 "capacity": int(row["capacity"]), "rows": []})
            d = {key: float(row[key]) for key in FIELDS if key != "state"}
            if any(not math.isfinite(x) for x in d.values()):
                raise ValueError(f"Non-finite measurement on line {line}")
            for key in ("fill", "min_fill", "max_fill", "underruns", "overruns", "concealed", "discarded"):
                if int(d[key]) != d[key] or d[key] < 0:
                    raise ValueError(f"Invalid {key} on line {line}")
                d[key] = int(d[key])
            d["state"] = row["state"].lower()
            samples = entry["rows"]
            if not (0 < int(row["target"]) == entry["target"] <= entry["capacity"] == int(row["capacity"])
                    and 0 <= d["min_fill"] <= d["fill"] <= d["max_fill"] <= entry["capacity"]
                    and d["state"] in ("playing", "priming") and d["time_s"] >= 0):
                raise ValueError(f"Invalid clock trace on line {line}")
            if samples and (samples[-1][0] >= d["time_s"] or any(
                    samples[-1][i] > d[FIELDS[i]] for i in range(7, 11))):
                raise ValueError(f"Non-monotonic clock or event counter on line {line}")
            samples.append([d[key] for key in FIELDS])
    if not scenarios or any(len(s["rows"]) < 2 for s in scenarios.values()):
        raise ValueError("Each scenario needs two or more samples")
    with (RESULTS / "clock_summary.csv").open(newline="", encoding="utf-8") as source:
        for row in csv.DictReader(source):
            entry = scenarios[row["case"]]
            info = {key: float(v) for key, v in row.items() if key != "case"}
            final = dict(zip(FIELDS, entry["rows"][-1], strict=True))
            if ("info" in entry or entry["target"] != info["target"]
                    or entry["capacity"] != info["capacity"]
                    or final["underruns"] != info["underruns"]
                    or final["overruns"] != info["overruns"]
                    or final["discarded"] != info["discarded"] + info["rejected"]
                    or abs(final["true_ppm"] - info["true_final_ppm"]) > 0.0001
                    or abs(final["time_s"] - info["duration_s"]) > 0.02):
                raise ValueError(f"Trace and summary disagree for {row['case']}")
            entry["info"] = info
    if any("info" not in s for s in scenarios.values()):
        raise ValueError("Missing case in clock_summary.csv")
    return json.dumps(list(scenarios.values()), separators=(",", ":"), allow_nan=False)


def replays():
    traces = []
    for filename in ("replay.csv", "replay_1024.csv"):
        with (RESULTS / filename).open(encoding="utf-8", newline="") as f:
            rows = [{k: float(v) for k, v in row.items()} for row in csv.DictReader(f)]
        if (len(rows) != 34 or any(r["target"] >= r["capacity"] or
                abs(r["target_ms"] - r["target"] / 48) > .0001 for r in rows)):
            raise ValueError(filename)
        traces.append(rows)
    return json.dumps(traces, allow_nan=False)


PAGE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="light">
<title>cl48 · Clock drift and buffer control</title>
<style>
:root{--fg:#142c36;--muted:#506671;--line:#d6e0e1;--grid:#e6eeef;--teal:#006d61;--violet:#5752b0;
  --flag:#b64119;--bg:#f2f6f5;--dash:#846119;background:var(--bg);color:var(--fg);
  font:15px/1.45 system-ui,-apple-system,sans-serif;font-variant-numeric:tabular-nums}
*{box-sizing:border-box}body,h1,h2,h3,p{margin:0}main{max-width:1150px;margin:auto;padding:25px 34px 40px}
header,.flex,.brand,.choose,.line,.legend,.zoom,.scale,.read{display:flex;align-items:center}
header,.flex,.line{justify-content:space-between;gap:10px}
header{padding-bottom:15px;border-bottom:1px solid #cddada;color:var(--muted);font-size:14px}
header>strong{font-size:14px;color:var(--fg);font-weight:600}.brand{gap:12px}
.brand b{font-size:21px;letter-spacing:-.6px;color:var(--fg)}
.brand span{border-left:1px solid #c4d1d2;padding-left:12px}
h1{font-size:clamp(28px,4vw,41px);letter-spacing:-.046em;line-height:1.16;font-weight:680;margin:20px 0 6px}
h2{font-size:20px;letter-spacing:-.03em}h3{font-size:16px;letter-spacing:-.018em}
p,small,footer{color:var(--muted)}p{max-width:98ch}button,input,select{font:inherit;color:inherit;cursor:pointer}
button{border:none;background:none;padding:0}button:disabled{opacity:.44;cursor:default}
:focus-visible{outline:3px solid #3683fb;outline-offset:3px}
.box{background:white;border:1px solid var(--line);border-radius:18px;margin:19px 0 22px;
  padding:18px 24px;box-shadow:0 2px 5px #16313805}
.choose,.scale,.zoom,.read,.legend{gap:8px}.choose,.flex,.line,.legend{flex-wrap:wrap}
.choose{gap:8px;margin-bottom:8px}
.choose button,.zoom button,.scale button,#event{font-size:13px;line-height:1.3;font-weight:600;
  color:var(--muted);padding:7px 11px;border-radius:7px;white-space:nowrap}
.choose button,#event{border:1px solid var(--line)}
button:hover:not([aria-pressed=true],:disabled){background:#e3efee;color:var(--fg)}
button[aria-pressed=true]{background:var(--fg);border-color:var(--fg);color:white}
#event{color:var(--flag);border-color:#efcbc0}#caseNote{font-size:14px;max-width:none}#settings{font-size:12px;color:var(--muted);line-height:1.6;margin-top:6px}
.summary{margin:15px 0 17px;display:grid;grid-template-columns:repeat(4,minmax(0,1fr));border:1px solid var(--line);border-radius:12px}
.summary div{padding:10px 14px}
.summary div+div{border-left:1px solid var(--line)}
.summary span,.summary small{display:block;color:var(--muted);font-size:12px;font-weight:500}
.summary b{display:block;font-size:clamp(18px,2vw,24px);line-height:1.48;letter-spacing:-.03em}
.summary b small{font-size:.65em;display:inline}
.teal{color:var(--teal)}.purple{color:var(--violet)}.warm{color:var(--flag)}
.tools{margin-bottom:14px}.zoom,.scale{background:var(--bg);gap:2px;padding:3px;border-radius:9px}
.zoom button,.scale button{font-size:12px;min-width:34px;padding:6px 9px}
.read{flex:auto;gap:13px;flex-wrap:wrap}
#time{font-weight:680;font-size:18px;letter-spacing:-.03em;line-height:1.2}
#state,#span{font-size:13px;color:var(--muted)}
.legend{font-size:13px;gap:15px}.legend span{display:inline-flex;align-items:center;gap:5px}
.legend i{border-top:3px solid currentColor;width:18px;display:inline-block}
.legend .ref i{border-top:2px dashed var(--dash)}.legend b{font-weight:650}
.legend .band i{height:11px;border:1px solid #9bcac6;background:#d0eae7;border-radius:2px}
svg.plot{display:block;width:100%;height:170px;touch-action:pan-y;cursor:crosshair;overflow:visible}
svg.plot text{font:11px system-ui,sans-serif;fill:var(--muted)}
.line{gap:5px 18px}.group+.group{margin-top:10px}#offset{height:112px}
input[type=range]{accent-color:var(--teal);width:100%;margin:6px 0 0}
.ins{font-size:13px;color:var(--muted);margin:4px 0 0}.ins b{color:var(--flag)}
.compare{margin:0 4px}table{border-collapse:collapse;width:100%;margin-top:7px;font-size:14px}
th,td{text-align:right;padding:10px 8px;border-bottom:1px solid var(--line);font-weight:500}
th{color:var(--muted);font-size:12px}td:first-child,th:first-child{text-align:left;font-weight:600}
td button{color:var(--teal);font-weight:650;text-align:left}td button:hover{text-decoration:underline}
tr.current{background:#e4f1ee}footer{font-size:13px;margin:16px 4px;line-height:1.65}
footer p{max-width:none;margin:6px 0}footer b{color:var(--fg)}
@media(max-width:850px){main{padding:18px}.box{padding:14px}.summary div{padding:8px 10px}
.legend{gap:10px}td,th{padding:9px 5px;font-size:12px}}
@media(max-width:710px){
main{padding:14px 11px 22px}header{padding-bottom:12px}.brand{gap:7px}.brand span{display:none}
.box{padding:12px 10px;margin:15px 0}p{font-size:14px}.choose{gap:5px}.choose button{font-size:12px;padding:7px 8px}
.summary{grid-template-columns:repeat(2,minmax(0,1fr));margin:11px 0}
.summary div{padding:7px 9px}.summary div:nth-child(3){border-left:0}
.summary div:nth-child(n+3){border-top:1px solid var(--line)}
.summary span,.summary small{font-size:11px}
.read{width:100%;justify-content:start;gap:5px 10px}.tools{gap:7px}.line{align-items:start;flex-direction:column}
.legend{font-size:12px;gap:4px 12px}.legend i{width:13px}svg.plot{height:163px}svg.plot text{font-size:10px}
.zoom button,.scale button{font-size:11px;padding:6px 7px;min-width:27px}
#event{font-size:12px;padding:6px}.ins,#span,#state,footer{font-size:12px}
.compare{margin:15px 0}table,tbody,tr,td{display:block}thead{display:none}
tr{padding:8px 10px;border:1px solid var(--line);border-radius:11px;margin:8px 0;background:white}
td{display:flex;gap:10px;justify-content:space-between;padding:2px;font-size:13px;border:0}
td:first-child{padding:3px 2px 5px;font-size:15px}
td:not(:first-child)::before{content:attr(data-label);font-weight:450;color:var(--muted)}}
@media print{main{padding:0}.box{break-inside:avoid}input[type=range],.ins,.scale,.zoom,#event{display:none}}
</style>
</head>
<body>
<main>
<header>
<div class="brand">
<svg viewBox="0 0 32 32" width="31" height="31" aria-hidden="true">
<rect width="32" height="32" rx="8" fill="#086d64"/>
<path d="M6 14v4m5-9v14m5-18v22m5-16v10m5-7v4" stroke="white" stroke-width="2.6" stroke-linecap="round"/>
</svg><b>cl48</b><span>Asynchronous sample rate conversion</span>
</div>
<strong>48 kHz &nbsp;→&nbsp; 44.1 kHz</strong>
</header>
<h1>Clock drift and buffer control</h1>
<p>When the input clock runs fast, the queue tends to grow. A positive correction consumes more input per output frame.
The controller uses the buffer level to track drift while smoothing short bursts of delivery jitter.</p>
<section class="box" aria-label="Clock simulations">
<div class="choose" id="choices" role="group" aria-label="Simulation"></div>
<p id="caseNote"></p>
<div id="settings"></div>
<div class="summary" id="summary"></div>
<div class="flex tools">
<div class="read"><output id="time" for="seek"></output><span id="state"></span>
<button type="button" id="event">Next fault</button></div>
<div class="scale" id="scale" role="group" aria-label="Queue units"></div>
<div class="zoom" id="zoom" role="group" aria-label="Zoom around the selected time"></div>
</div>
<div class="group">
<div class="line"><h3 id="ylabel"></h3><div class="legend" id="fillLegend"></div></div>
<svg id="fill" class="plot" role="img" aria-label="Input queue and target over time"></svg>
</div>
<div class="group">
<div class="line"><h3>Rate correction · ppm</h3><div class="legend" id="clockLegend"></div></div>
<svg id="clock" class="plot" role="img" aria-label="Rate command and actual clock offset over time"></svg>
</div>
<div class="group" id="offsetGroup">
<div class="line"><h3>Delivery jitter · µs</h3><div class="legend" id="offsetLegend"></div></div>
<svg id="offset" class="plot" role="img" aria-label="Latest input delivery offset at each reported time"></svg>
</div>
<input id="seek" type="range" min="0" step="1" aria-label="Select a time in the simulation">
<div class="flex"><p class="ins">Select a time on any chart or use the slider. Zoom follows the selected time.</p><span id="span"></span></div>
<p class="ins" id="warning"></p>
</section>
<section class="compare">
<h2>All simulations</h2>
<p class="ins" id="compare"></p>
<table><thead><tr id="columns"></tr></thead><tbody id="rows"></tbody></table>
</section>
<section class="box" aria-label="Measured callback replay">
<h2>How much headroom did the host need?</h2>
<p>Two timer threads emulated independent devices on a shared Linux VM. Replay the same callback entry order with different buffer settings.
Both 15-second recordings used 32-frame blocks and a +300 ppm mismatch.</p>
<div id="recordings" class="choose" style="margin:15px 0" aria-label="Recording"></div>
<div class="line"><label for="depth">Target depth at a capacity of 2,048 frames</label><b id="depthText"></b></div>
<input id="depth" type="range" min="0" max="30" step="1" value="6">
<div class="summary" id="replayMetrics"></div>
<h3>Smaller queues on the same recording</h3>
<table><thead><tr><th>Target</th><th>Capacity</th><th>Queue target</th><th>State size</th><th>Underruns</th><th>Overruns</th><th>Concealed after start</th></tr></thead>
<tbody id="smallQueues"></tbody></table>
<p class="ins">A deeper target adds delay and protects against late capture. More capacity at a fixed target absorbs larger arrival bursts.
Replay ignores execution time and preserves the recorded order of callback starts. Meeting device deadlines is a separate requirement.</p>
</section>
<footer>
<p><b>How to read the traces.</b> Every 20 ms, the shaded band records the minimum and maximum depth seen before output requests, including startup. The chart reports values at the end of each window. The solid line tracks filtered depth after accounting for the fractional read position. The jitter readout uses the latest delivered input packet. A brief fault can finish before the next report.</p>
<p><b>Clock offset.</b> The dashed line shows the relative rate error of the two clocks in parts per million (ppm). Each clock is first divided by its nominal frequency. A 100 ppm offset corresponds to 4.8 extra input frames per second at a nominal sink rate. The solid line shows the correction applied by the proportional–integral controller. Limits on the magnitude and slew rate bound its response while playing.</p>
<p><b>Timing and recovery.</b> Queue time uses 48 input frames per millisecond. Mean age tracks the first requested sample from physical capture to playback request in the simulation, including packet timing. Filter delay, device buffering and scheduling add to that time. Mean and standard deviation use successful requests in the final eight seconds. Concealed output in the table excludes startup priming. Lost input counts rejected packets and buffered frames flushed during recovery.</p>
<p><b>Simulation boundaries.</b> Each marker identifies a reporting window with at least one underrun or overrun. Simulated clocks drive the C converter. Hardware timing can differ.</p>
</footer>
<noscript>Enable JavaScript to explore the simulations offline.</noscript>
</main>
<script>
'use strict';
const cases=__DATA__, $=id=>document.getElementById(id);
const [TIME,FILL,LOW,HIGH,FILTER,TRUTH,RATE,UNDER,OVER,SILENT,DROP,STATE,JITTER]=Array.from({length:13},(_,i)=>i);
const titles={nominal:'Nominal',faster:'Faster input',slower:'Slower input',reversal:'Drift reversal',
  jitter:'Packet jitter',outage:'Outage',saturation:'Saturation',low_latency:'Low latency',open_loop:'Fixed ratio'};
const describe={
  nominal:'The input and output clocks run at their nominal rates. Packet boundaries can still move the queue level.',
  faster:'The source runs fast relative to the sink. Compare this case with Fixed ratio to see the same clock mismatch without feedback.',
  slower:'The source clock runs slow relative to the sink. A negative command reduces the drain rate.',
  reversal:'At 20 seconds the input changes from +270 to −230 ppm. The output holds at +20 ppm. Watch the command change direction as the queue returns toward its target.',
  jitter:'Irregular packet delivery changes queue depth from one request to the next. Compare the delivery jitter with the smoother rate command.',
  outage:'Input packets go missing for 50 ms at six seconds. The queue drains and playback primes again. Zoom in around the orange marker to inspect recovery.',
  saturation:'The simulated clock mismatch exceeds the correction limit. Watch for a sustained gap between the command and the true offset.',
  open_loop:'The ratio stays at 160/147 input frames per output. Input accumulates until overflow forces a reset. Compare Faster input for the same clocks with feedback.',
  low_latency:'Smaller input packets and a lower fill target reduce queue delay. There is less time to absorb a late delivery.'
};
const integer=x=>x.toLocaleString('en-US'), num=(x,n)=>Number(x.toFixed(n)).toString().replace('-','−');
const sign=(x,n=1)=>((x>=.5*10**(-n))?'+':'')+num(x,n);
const clamp=(v,lo,hi)=>Math.min(hi,Math.max(lo,v));
const button=(id,text,click)=>{
  const b=document.createElement('button');b.type='button';b.textContent=text;b.onclick=click;$(id).append(b);return b;
};
const pressed=(id,n)=>Array.from($(id).children).forEach((b,i)=>b.setAttribute('aria-pressed',String(i===n)));
const factors=[1,4,16,64];
let run,rows,idx=0,zoom=1,unit=1,lo=0,hi=0,charts=[];
const fv=(v,n=1)=>num(v/unit,unit===1?n:3);
const seconds=v=>num(v,3)+' s';
const count=x=>x[UNDER]+x[OVER];
const labels=['Simulation','Target','Mean age','Final offset','Mean command','Underruns','Overruns','Concealed output','Lost input'];
$('columns').innerHTML=labels.map(x=>'<th scope="col">'+x+'</th>').join('');
const cell=(label,text,c='')=>'<td data-label="'+label+'" class="'+c+'">'+text+'</td>';
cases.forEach((u,k)=>{
  u.title=titles[u.name]||u.name.replace(/[_-]/g,' ');
  u.events=[];u.offset=false;
  u.rows.forEach((v,i)=>{
    if(v[JITTER]!==0)u.offset=true;
    if(count(v)>(i===0?0:count(u.rows[i-1])))u.events.push(i);
  });
  const last=u.last=u.rows[u.rows.length-1];
  button('choices',u.title,()=>select(k));
  const tr=document.createElement('tr');
  tr.innerHTML='<td><button type="button">'+u.title+'</button></td>'+
    cell(labels[1],u.target+' fr')+cell(labels[2],u.info.mean_age_ms.toFixed(3)+' ms')+
    cell(labels[3],sign(last[TRUTH],2)+' ppm')+cell(labels[4],sign(u.info.mean_ppm,2)+' ppm')+
    cell(labels[5],integer(last[UNDER]),last[UNDER]?'warm':'')+cell(labels[6],integer(last[OVER]),last[OVER]?'warm':'')+
    cell(labels[7],integer(u.info.post_start_concealed)+' fr')+cell(labels[8],integer(last[DROP])+' fr');
  tr.querySelector('button').onclick=()=>{select(k);$('choices').scrollIntoView({block:'start'})};
  $('rows').append(tr);
});
['Frames','ms'].forEach((t,i)=>button('scale',t,()=>{unit=i?48:1;pressed('scale',i);draw()}));
factors.forEach((z,i)=>button('zoom',i?z+'×':'Full',()=>{zoom=z;pressed('zoom',i);windowAt(idx)}));
const feedback=cases.find(v=>v.name==='faster'),fixed=cases.find(v=>v.name==='open_loop');
if(feedback && fixed){
  $('compare').textContent='At '+sign(fixed.last[TRUTH],2)+' ppm, the fixed ratio caused '+
    integer(fixed.last[OVER])+' overruns in '+fixed.info.duration_s+' seconds. With feedback, the same clocks produced '+
    integer(feedback.last[OVER])+' overruns. Select a simulation name to inspect it.';
}
function metric(title,value,info,color=''){
  return '<div><span>'+title+'</span><b class="'+color+'">'+value+'</b><small>'+info+'</small></div>';
}
function select(k){
  run=cases[k];rows=run.rows;zoom=1;
  pressed('choices',k);pressed('zoom',0);pressed('scale',unit===1?0:1);
  Array.from($('rows').children).forEach((tr,i)=>tr.className=i===k?'current':'');
  $('caseNote').textContent=describe[run.name]||'Select a time below to inspect the controller.';
  const a=run.last,info=run.info,regime=run.events.length!==0;
  $('settings').textContent=info.packet+' frames per capture · '+info.block+' frames per pull · '+
    sign(info.source_initial_ppm)+' ppm input at start · '+sign(info.sink_ppm)+' ppm output · '+
    info.jitter_max_us+' µs max jitter · '+(info.limit_ppm?'±'+integer(info.limit_ppm)+' ppm limit':'Correction disabled')+
    (regime?' · First recovery after '+num(info.first_recovery_ms,3)+' ms':'');
  $('summary').innerHTML=metric('Target queue',num(run.target/48,3)+' <small>ms</small>',run.target+' of '+run.capacity+' frames','teal')+
    metric('Mean sample age',info.mean_age_ms.toFixed(3)+' <small>ms</small>','First audio at '+info.start_ms.toFixed(3)+' ms')+
    metric('Mean command',sign(info.mean_ppm,2)+' <small>ppm</small>','Std dev '+info.std_ppm.toFixed(2)+' ppm','purple')+
    metric('Underruns / overruns',integer(a[UNDER])+' / '+integer(a[OVER]),num(info.duration_s,2)+' s simulated',regime?'warm':'teal');
  $('warning').innerHTML=regime?'<b>Orange lines mark new buffer faults.</b> Use the fault button to zoom in.':'';
  $('offsetGroup').hidden=!run.offset;
  $('event').hidden=!regime;
  $('event').textContent=run.events.length===1?'Inspect fault':'Next fault';
  $('seek').max=rows.length-1;
  let focus=run.events[0];
  if(focus===undefined)focus=rows.findIndex(r=>r[TRUTH]!==rows[0][TRUTH]);
  if(focus<0)focus=rows.length-1;
  windowAt(focus);
}
function windowAt(i){
  idx=i;
  const size=Math.min(rows.length,Math.max(9,Math.ceil(rows.length/zoom)));
  lo=clamp(i-Math.floor(size/2),0,rows.length-size);hi=lo+size-1;draw();
}
function legend(color,title,value,css=''){
  return '<span class="'+css+'"><i style="color:'+color+'"></i>'+title+' <b style="color:'+color+'">'+value+'</b></span>';
}
function inspect(i){
  if(i<lo||i>hi){windowAt(i);return}
  idx=i;
  const a=rows[i];
  $('time').textContent=seconds(a[TIME]);
  $('state').textContent=(a[STATE]==='playing'?'Playing':'Priming')+
    (run.events.length?' · '+integer(a[UNDER])+' under / '+integer(a[OVER])+' over':'');
  $('seek').value=i;
  $('seek').setAttribute('aria-valuetext',seconds(a[TIME])+', '+a[FILL]+' input frames, '+sign(a[RATE])+' ppm');
  $('fillLegend').innerHTML=legend('var(--teal)','Filtered',fv(a[FILTER]))+
    legend('var(--muted)','Fill',fv(a[FILL])+' ['+fv(a[LOW])+'–'+fv(a[HIGH])+']','band')+
    legend('var(--dash)','Target',fv(run.target),'ref');
  $('clockLegend').innerHTML=legend('var(--violet)','Command',sign(a[RATE]))+legend('var(--dash)','True',sign(a[TRUTH]),'ref');
  $('offsetLegend').innerHTML=legend('#226992','Latest packet',sign(a[JITTER]))+
    legend('var(--dash)','On time','0','ref');
  for(const q of charts){
    const x=q.X(i), y=q.Y(a[q.k]/q.div);
    $(q.id+'Cursor').innerHTML='<path d="M'+x+' 10V'+q.end+'" stroke="#78909a" stroke-dasharray="3 3"/>'+
      '<circle cx="'+x+'" cy="'+y+'" r="4.4" fill="'+q.color+'" stroke="white" stroke-width="1.6"/>';
  }
}
function gridStep(x){
  const p=10**Math.floor(Math.log10(Math.max(1e-8,x)));
  return p*([1,2,2.5,5,10].find(n=>n*p>=x)||10);
}
function drawChart(id){
  const isFill=id==='fill',el=$(id),w=el.clientWidth||950,h=el.clientHeight||170;
  const jitter=id==='offset',k=isFill?FILTER:jitter?JITTER:RATE,div=isFill?unit:1;
  const color=isFill?'#006d61':jitter?'#226992':'#5752b0';
  const ref=i=>isFill?run.target/div:jitter?0:rows[i][TRUTH];
  let min=Infinity,max=-Infinity;
  for(let i=lo;i<=hi;i++){
    const r=rows[i];
    min=Math.min(min,r[k]/div,ref(i),isFill?r[LOW]/div:Infinity);
    max=Math.max(max,r[k]/div,ref(i),isFill?r[HIGH]/div:-Infinity);
  }
  const pad=Math.max((max-min)*.08,isFill?1/div:1);
  min-=pad;max+=pad;
  if(isFill)min=Math.max(min,0);
  const step=gridStep((max-min)/(jitter?3:4));
  min=Math.floor(min/step)*step;max=Math.ceil(max/step)*step;
  const top=10,end=h-23,left=w<520?46:58,right=w-20;
  const a=rows[lo][TIME],dur=rows[hi][TIME]-a;
  const xTime=t=>left+(right-left)*(t-a)/dur,X=i=>xTime(rows[i][TIME]),Y=y=>top+(end-top)*(max-y)/(max-min);
  const axis={a,dur,left,right};
  const s=[],pt=(x,y)=>x.toFixed(2)+' '+y.toFixed(2);
  function line(x1,y1,x2,y2,stroke){
    s.push('<path d="M'+pt(x1,y1)+'L'+pt(x2,y2)+'" fill="none" stroke="'+stroke+'"/>');
  }
  function text(x,y,anchor,v){
    s.push('<text x="'+x+'" y="'+y+'" text-anchor="'+anchor+'">'+v+'</text>');
  }
  for(let j=0;j<=Math.round((max-min)/step);j++){
    const n=min+j*step,y=Y(n);
    line(left,y,right,y,Math.abs(n)<1e-8?'#cadada':'#e6eeef');
    text(left-8,y+4,'end',num(n,6));
  }
  const divisions=clamp(Math.floor((right-left)/81),2,8);
  for(let j=0;j<=divisions;j++){
    const t=a+dur*j/divisions,x=xTime(t);
    line(x,top,x,end,'#e6eeef');
    text(x,end+17,j===0?'start':j===divisions?'end':'middle',num(t,dur<.1?4:dur<1?3:2)+' s');
  }
  let path='',band='',reference='';
  for(let i=lo;i<=hi;i++){
    const x=X(i),start=i===lo?'M':'L';
    path+=start+pt(x,Y(rows[i][k]/div));
    if(isFill)band+=start+pt(x,Y(rows[i][HIGH]/div));
    if(i===lo || ref(i)!==ref(i-1))
      reference+=i===lo?'M'+pt(x,Y(ref(i))):'H'+x.toFixed(2)+'V'+Y(ref(i)).toFixed(2);
  }
  if(isFill){
    for(let i=hi;i>=lo;i--)band+='L'+pt(X(i),Y(rows[i][LOW]/div));
    s.push('<path d="'+band+'Z" fill="#bde4df" fill-opacity=".68"/>');
  }
  s.push('<path d="'+path+'" fill="none" stroke="'+color+'" stroke-width="2.2" stroke-linejoin="round"/>');
  s.push('<path d="'+reference+'H'+right+'" fill="none" stroke="#956b17" stroke-width="1.5" stroke-dasharray="6 4"/>');
  for(const i of run.events)if(i>=lo&&i<=hi){
    const x=X(i);
    line(x,top,x,end,'#b64119');
    s.push('<path d="M'+pt(x-4,top-3)+'h8l-4 6Z" fill="#b64119"/>');
  }
  s.push('<g id="'+id+'Cursor"></g>');
  el.setAttribute('viewBox','0 0 '+w+' '+h);el.innerHTML=s.join('');
  return {id,X,Y,end,k,div,color,axis};
}
function draw(){
  $('ylabel').textContent='Input queue · '+(unit===1?'frames':'ms');
  charts=[drawChart('fill'),drawChart('clock')];
  if(run.offset)charts.push(drawChart('offset'));
  $('span').textContent=seconds(rows[lo][TIME])+' – '+seconds(rows[hi][TIME]);inspect(idx);
}
function pick(e){
  const axis=charts.find(q=>q.id===e.currentTarget.id).axis;
  const x=e.clientX-e.currentTarget.getBoundingClientRect().left;
  const t=axis.a+axis.dur*clamp((x-axis.left)/(axis.right-axis.left),0,1);
  let l=lo,r=hi;
  while(r-l>1){const m=(l+r)>>1;if(rows[m][TIME]<t)l=m;else r=m}
  inspect(t-rows[l][TIME]<=rows[r][TIME]-t?l:r);
}
for(const id of ['fill','clock','offset']){
  $(id).onpointerdown=pick;
  $(id).onpointermove=e=>{if(e.buttons)pick(e)};
}
$('seek').oninput=()=>inspect(Number($('seek').value));
$('event').onclick=()=>{
  if(zoom<16){zoom=16;pressed('zoom',2)}
  const next=run.events.includes(idx)&&run.events.length>1 ? run.events.find(i=>i>idx) : run.events.find(i=>i>=idx);
  windowAt(next??run.events[0]);
};
const recordings=__REPLAYS__;
let which=0;
function replay(k){
  which=k;
  pressed('recordings',k);
  const events=recordings[k], curr=events[3+Number($('depth').value)];
  $('depthText').textContent=curr.target+' frames · '+curr.target_ms.toFixed(2)+' ms';
  $('replayMetrics').innerHTML=metric('First audio',curr.first_audio_ms.toFixed(2)+' ms','from simulation start','teal')+
    metric('Underruns',curr.underruns,'late input',curr.underruns?'warm':'teal')+
    metric('Overruns',curr.overruns,'full queue',curr.overruns?'warm':'teal')+
    metric('Concealed frames',curr.post_start_concealed,'after startup',curr.post_start_concealed?'warm':'teal');
  $('smallQueues').innerHTML=events.slice(0,3).map(v=>'<tr><td>'+v.target+' fr</td>'+
    cell('Capacity',integer(v.capacity)+' fr')+cell('Queue target',v.target_ms.toFixed(2)+' ms')+
    cell('State size',integer(v.bytes)+' B')+cell('Underruns',v.underruns,v.underruns?'warm':'')+
    cell('Overruns',v.overruns,v.overruns?'warm':'')+cell('Concealed after start',integer(v.post_start_concealed)+' fr')+'</tr>').join('');
}
['Recording A','Recording B'].forEach((t,k)=>button('recordings',t,()=>replay(k)));
$('depth').value='6';
$('depth').oninput=()=>replay(which);
replay(0);
select(Math.max(0,cases.findIndex(u=>u.name==='reversal')));
window.addEventListener('resize',draw);
</script>
</body>
</html>
'''


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="compare the archived HTML")
    options = cli.parse_args()
    page = PAGE.replace("__DATA__", measurements()).replace("__REPLAYS__", replays())
    dest = RESULTS / "async.html"
    if options.check:
        if dest.read_text(encoding="utf-8") != page:
            raise SystemExit("async.html is stale")
        print("Verified async.html")
    else:
        dest.write_text(page, encoding="utf-8")
        print("Built async.html")


if __name__ == "__main__":
    main()
