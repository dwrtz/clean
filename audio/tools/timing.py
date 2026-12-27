#!/usr/bin/env python3
"""Generate the offline callback explorer from the archived stereo measurements."""
import argparse
import csv
import json
from pathlib import Path

RESULTS = Path(__file__).resolve().parents[1] / "results"
BLOCKS = (8, 16, 32, 64, 128)


def measurements():
    modes = {}
    for mode in ("paced", "dedicated", "burst"):
        series = {}
        with (RESULTS / (mode + ".csv")).open(newline="") as f:
            for r in csv.DictReader(f):
                # The 30k burst sweep is distinct from the 8k scaling experiment.
                if (r["mode"], r["quality"], r["layout"], r["channels"], r["threads"],
                    r["calls"]) != (mode, "hifi", "interleaved", "2", "1",
                                   "30000" if mode == "burst" else "3000"):
                    continue
                n = int(r["frames"])
                if n not in BLOCKS or r["kernel"] != "avx2":
                    continue
                if n in series or abs(float(r["budget_ns"]) - n * 1e9 / 48000) > 0.1:
                    raise ValueError(f"Ambiguous or invalid {mode} block {n}")
                series[n] = {k: float(r[k]) for k in (
                    "calls", "p99_ns", "compute_overruns", "release_to_done_p99_ns",
                    "release_to_done_max_ns", "deadline_misses", "wall_x_realtime",
                    "process_cpu_per_wall")}
        if set(series) != set(BLOCKS):
            raise ValueError(f"Missing {mode} blocks")
        modes[mode] = series
    return json.dumps(modes, separators=(",", ":"), allow_nan=False)


PAGE = '''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>cl48 · Callback timing</title>
<style>
:root{font:15px/1.5 system-ui,sans-serif;color:#142c36;background:#f2f6f5;
  font-variant-numeric:tabular-nums;--teal:#086d64;--muted:#506671;--line:#d6e0e1;--warn:#ac4218}
*{box-sizing:border-box}body{margin:0}main{max-width:1110px;padding:27px 32px;margin:auto}
header,.row,.tabs{display:flex;align-items:center;justify-content:space-between;gap:10px;flex-wrap:wrap}
header{border-bottom:1px solid #cddada;padding-bottom:15px;font-weight:600;font-size:14px}
header b{color:var(--teal);font-size:21px;letter-spacing:-.5px;margin-right:14px}
h1{font-size:clamp(28px,4vw,41px);letter-spacing:-.045em;margin:19px 0 2px;line-height:1.2}
h2{margin:0;font-size:20px;letter-spacing:-.03em}p,footer{margin:7px 0 0;color:var(--muted)}
.box{padding:20px 23px;background:white;border:1px solid var(--line);border-radius:18px;margin-top:18px}
.tabs{padding:4px;border-radius:10px;background:#eef3f2;gap:3px}
button,input{cursor:pointer;color:inherit;font:inherit}
button{border:none;padding:7px 16px;font-size:14px;font-weight:650;border-radius:7px;background:transparent}
button:hover{background:#e0ebea}button[aria-pressed=true]{color:white;background:#142c36}
.grid{display:grid;grid-template-columns:repeat(4,1fr);gap:10px;margin:18px 0 12px}
.grid div{border:1px solid var(--line);padding:11px 14px;border-radius:10px}
small{display:block;color:var(--muted);font-size:13px}
strong{display:block;color:var(--teal);font-size:clamp(19px,2.5vw,26px);letter-spacing:-.03em}
#cycle{display:grid;gap:5px;margin-top:14px}
#cycle button{padding:9px 0 7px;background:#f0f5f5;display:flex;align-items:center;
  justify-content:center;flex-direction:column;gap:2px;font-weight:500;min-width:0}
#cycle b{font-size:18px;color:var(--teal)}#cycle span{font-size:12px}
#cycle button[aria-pressed=true]{background:var(--teal)}#cycle [aria-pressed=true] b{color:white}
#cycle button:hover{box-shadow:inset 0 0 0 2px #1b9789}
#cycle .low{background:#eeeffa}#cycle .low b{color:#5555b8}
#step{width:100%;accent-color:var(--teal);margin:12px 0 0}#choice{font-weight:650}
.note,footer{font-size:13px;line-height:1.6}code{font-size:14px;color:#142c36}
#deadline{color:var(--teal);font-weight:650}
table{width:100%;border-collapse:collapse;margin:10px 0 12px;font-size:14px}
td,th{text-align:right;padding:10px 5px;border-bottom:1px solid var(--line)}
th{color:var(--muted);font-size:12px}td:first-child,th:first-child{text-align:left;font-weight:650}
.late{color:var(--warn);font-weight:700}.ok{color:var(--teal);font-weight:650}
footer{margin:16px 4px}details{margin-top:14px}summary{cursor:pointer;font-weight:650}
@media(max-width:740px){
main{padding:16px 11px}.box{padding:15px 11px}header{font-size:12px}header b{font-size:17px;margin-right:6px}
.grid{grid-template-columns:repeat(2,1fr);gap:7px}.grid div{padding:8px 10px}
#cycle{gap:4px}#cycle button{padding:6px 0}#cycle b{font-size:14px}#cycle span{font-size:11px}
.tabs{flex:auto}.tabs button{flex:auto;padding:7px}p{font-size:14px}
table,tbody,td,tr{display:block}thead{display:none}tr{padding:8px 0}
td{display:flex;justify-content:space-between;padding:4px;font-size:13px}
td:first-child{background:#eef3f2;border-radius:5px}td:not(:first-child)::before{content:attr(data-label);font-weight:400;color:var(--muted)}
}
</style>
</head>
<body>
<main>
<header><span><b>cl48</b>Callback timing</span><span>48 kHz → 44.1 kHz</span></header>
<h1>How many frames come back?</h1>
<p>Every 160 input frames produce 147 output frames. Short blocks can return different counts even when the input size stays fixed.</p>
<section class="box">
<div class="row"><h2>Input frames per callback</h2><div id="sizes" class="tabs" role="group" aria-label="Block size"></div></div>
<div class="grid" aria-live="polite">
<div><small>Output frames</small><strong id="returned"></strong></div>
<div><small>Residue before → after</small><strong id="state"></strong></div>
<div><small>Total in → out</small><strong id="total"></strong></div>
<div><small>Block duration</small><strong id="period"></strong></div>
</div>
<div class="row"><span id="choice"></span><small>Each cell shows output frames above the next residue.</small></div>
<div id="cycle" role="group" aria-label="Select a callback in the repeating cycle"></div>
<input id="step" type="range" aria-label="Callback number" min="1" max="20" step="1" value="1">
<p id="formula"></p>
<p class="note">The first output occurs at time zero. After N input frames, the output count is ⌈147N / 160⌉.
The residue r counts ticks until the next output, with 147 ticks per input frame and 160 per output frame.</p>
</section>
<section class="box">
<div class="row"><h2>Measured callback timing</h2><span id="deadline"></span></div>
<p>HiFi · Stereo interleaved · One thread · AVX2</p>
<table aria-label="Timing for selected block size">
<thead><tr><th>Run</th><th>Process<br>p99</th><th>Process<br>overruns</th><th>Scheduled to<br>finish p99</th><th>Worst scheduled<br>to finish</th><th>Deadline<br>misses</th><th>CPU<br>cores</th></tr></thead>
<tbody id="runs"></tbody>
</table>
<p id="burst"></p>
<p class="note">Process time covers the in-place C call. Scheduled-to-finish time also includes late starts and copying the input.
Each overrun or miss exceeded one block duration. Polling keeps a CPU busy between calls. Burst runs have no scheduled releases.</p>
<details open><summary>Deadline misses at every block size</summary>
<table aria-label="Miss counts across all block sizes">
<thead><tr><th>Run</th><th>8 frames</th><th>16 frames</th><th>32 frames</th><th>64 frames</th><th>128 frames</th></tr></thead>
<tbody id="misses"></tbody>
</table>
</details>
<p class="note">Each timer and polling run covered 3,000 calls. A p99 within budget can still hide missed deadlines.
These are observations on a shared Linux host with an AMD EPYC 9V74 processor. They provide no hard real-time guarantee.</p>
</section>
<footer><b>Latency.</b> HiFi adds 71.9 µs of filter group delay at 1 kHz and 504.6 µs at 20 kHz.
This signal delay is separate from the callback deadline. Input collection, output buffering and device queues also affect end-to-end latency.</footer>
</main>
<script>
'use strict';
const data=__DATA__, sizes=[8,16,32,64,128], $=id=>document.getElementById(id);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const count=n=>Math.floor((147*n+159)/160);
const us=ns=>(ns/1000).toFixed(ns<10000?3:1)+' µs';
const integer=n=>n.toLocaleString('en-US');
const labels=['Process p99','Process overruns','Scheduled to finish p99','Worst scheduled to finish','Deadline misses','CPU cores'];
const names={paced:'Timer',dedicated:'Polling',burst:'Burst'};
const cell=(label,text,style='')=>'<td data-label="'+label+'" class="'+style+'">'+text+'</td>';
const flag=n=>n?'late':'ok';
const events=(n,r)=>integer(n)+' / '+integer(r.calls);
function timing(n){
  $('deadline').textContent=us(n*1e9/48000)+' deadline';
  let rows='',all='';
  for(const mode of ['paced','dedicated','burst']){
    const r=data[mode][n],scheduled=mode!=='burst';
    rows+='<tr><td>'+names[mode]+'</td>'+cell(labels[0],us(r.p99_ns))+
      cell(labels[1],events(r.compute_overruns,r),flag(r.compute_overruns))+
      cell(labels[2],scheduled?us(r.release_to_done_p99_ns):'—')+
      cell(labels[3],scheduled?us(r.release_to_done_max_ns):'—')+
      cell(labels[4],scheduled?events(r.deadline_misses,r):'—',scheduled?flag(r.deadline_misses):'')+
      cell(labels[5],r.process_cpu_per_wall.toFixed(3))+'</tr>';
    if(scheduled)all+='<tr><td>'+names[mode]+'</td>'+sizes.map(k=>{
      const misses=data[mode][k].deadline_misses;
      return cell(k+' frames',misses,flag(misses));
    }).join('')+'</tr>';
  }
  $('runs').innerHTML=rows;
  $('misses').innerHTML=all;
  $('burst').textContent='In the 30,000-call burst test, the processor ran at '+data.burst[n].wall_x_realtime.toFixed(1)+'× real time including copies, timing and checksums.';
}
let size,cycle;
function select(i){
  const {m,r,next}=cycle[i],total=(i+1)*size;
  $('returned').textContent=m;
  $('state').textContent=r+' → '+next;
  $('total').textContent=total+' → '+count(total);
  $('period').textContent=us(size*1e9/48000);
  $('choice').textContent='Callback '+(i+1)+' of '+cycle.length+' in one cycle';
  $('formula').textContent='This call returns ⌊(147 × '+size+' + 159 − '+r+') / 160⌋ = '+m+
    ' frames. The next residue is '+r+' + 160 × '+m+' − 147 × '+size+' = '+next+'.';
  $('step').value=i+1;
  Array.from($('cycle').children).forEach((b,k)=>b.setAttribute('aria-pressed',i===k));
}
function layout(){
  const cols=cycle.length===20?($('cycle').clientWidth<490?5:10):
    cycle.length===10 && $('cycle').clientWidth<490?5:cycle.length;
  $('cycle').style.gridTemplateColumns='repeat('+cols+',1fr)';
}
function choose(n){
  size=n;
  cycle=Array.from({length:160/gcd(n,160)},(_,i)=>{
    const prev=count(i*n),r=prev*160-147*i*n,m=count((i+1)*n)-prev;
    return {m,r,next:r+160*m-147*n};
  });
  $('step').max=cycle.length;
  Array.from($('sizes').children).forEach((b,i)=>b.setAttribute('aria-pressed',sizes[i]===n));
  $('cycle').replaceChildren();
  cycle.forEach(({m,next},i)=>{
    const b=document.createElement('button');
    b.className=m===Math.floor(n*147/160)?'low':'';
    b.innerHTML='<b>'+m+'</b><span>'+next+'</span>';
    b.setAttribute('aria-label','Callback '+(i+1)+', '+m+' frames, residue '+next);
    b.onclick=()=>select(i);
    $('cycle').append(b);
  });
  layout();select(0);timing(n);
}
sizes.forEach(n=>{
  const b=document.createElement('button');b.textContent=n;b.onclick=()=>choose(n);$('sizes').append(b);
});
$('step').oninput=()=>select(Number($('step').value)-1);
choose(32);
window.addEventListener('resize',layout);
</script>
</body>
</html>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    page = PAGE.replace("__DATA__", measurements())
    target = RESULTS / "timing.html"
    if args.check:
        if target.read_text(encoding="utf-8") != page:
            raise SystemExit("timing.html is stale")
        print("Verified timing.html")
    else:
        target.write_text(page, encoding="utf-8")
        print("Built timing.html")


if __name__ == "__main__":
    main()
