#!/usr/bin/env python3
"""Build the offline response explorer after make build/libcl48.so and tests/quality.py."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np
from scipy.fft import rfft

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "results" / "response.html"
sys.path.insert(0, str(ROOT / "tests"))
import quality as qa


def series(x, precision=5):
    return np.round(x, precision).tolist()


def data():
    report = json.loads(qa.REPORT.read_text())
    dll = qa.load_library()
    profiles = []
    for q, (key, edge, rejection, latency) in enumerate(qa.PROFILES):
        # Replay the C impulses and require agreement with the archived run.
        h, impulse, _ = qa.impulses(dll, q, 0, qa.coefficients(key))
        spec, carrier, rms = qa.spectrum(h, edge, rejection, latency)
        qa.check_archive(impulse, report[key]["impulse"])
        qa.check_archive(spec, report[key]["spectrum"])

        # Interleave phases into the single high-rate causal FIR. Its first
        # moment gives the derivative needed for carrier group delay at 10 Hz.
        proto = h.T.ravel()
        moment = proto * np.arange(len(proto)) / qa.UP
        derivative = rfft(moment, n=qa.FS*qa.UP//10)[:edge//10+1] / qa.UP
        delay = (derivative / carrier[:edge+1:10]).real * (1e6 / qa.FS)
        for freq, value in spec["group_delay_by_hz"].items():
            np.testing.assert_allclose(delay[int(freq)//10], value["us"], atol=1e-6)
        # With an impulse at input frame zero, outputs pick every 160th tap.
        aligned = np.zeros(141)
        aligned[:len(proto[::qa.DOWN])] = proto[::qa.DOWN]
        profiles.append({
            "name": ("Fast", "HiFi", "Linear")[q], "edge": edge, "taps": h.shape[1],
            "delay": series(delay, 4), "gain": series(qa.db(rms[::10]), 5),
            "ripple": series(1000 * qa.db(abs(carrier[:edge+1:10])), 5),
            "alias": series(qa.db(rms[qa.NYQUIST:]), 4), "impulse": series(aligned, 7),
            "worst": round(spec["worst_stopband_rms_db"], 2),
            "rippleMax": round(spec["max_abs_passband_error_db"], 6),
        })
    return json.dumps(profiles, separators=(",", ":"), allow_nan=False)


HTML = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="light">
<title>cl48 · Filter response</title>
<style>
:root{
  --fg:#142c36;--muted:#506671;--border:#d6e0e1;--grid:#e7eded;--accent:#086d64;
  background:#f2f6f5;color:var(--fg);font:15px/1.5 system-ui,-apple-system,sans-serif;
  font-variant-numeric:tabular-nums;
}
*{box-sizing:border-box}
body{margin:0}
main{max-width:1136px;margin:auto;padding:28px 36px 36px}
header,.head,.tabs,.bar,.line,.brand,.title{display:flex;align-items:center}
header,.head,.bar,.line{justify-content:space-between}
header{padding-bottom:18px;border-bottom:1px solid #cddada;color:var(--muted)}
.brand{font-size:14px;gap:12px}
.brand b{font-size:21px;letter-spacing:-.6px;color:var(--fg)}
.brand span{padding-left:12px;border-left:1px solid #c4d1d2}
.rate{font-size:14px;font-weight:600;color:var(--fg)}
h1,h2,p{margin:0}
h1{font-size:clamp(28px,4vw,41px);letter-spacing:-.045em;line-height:1.15;font-weight:680;margin:23px 0 7px}
h2{font-size:20px;letter-spacing:-.03em}
p{color:var(--muted)}
.box{background:white;border:1px solid var(--border);border-radius:18px;box-shadow:0 3px 6px #15372a04;
  padding:22px 25px 19px;margin:22px 0 26px}
button,input{font:inherit;color:inherit;cursor:pointer}
button{border:0;background:none}
button:focus-visible,input:focus-visible{outline:3px solid #3581f6;outline-offset:3px}
.tabs{gap:3px;background:#eef3f2;padding:4px;border-radius:10px}
.tabs button{padding:8px 14px;font-size:14px;font-weight:600;color:var(--muted);border-radius:7px}
.tabs button[aria-pressed=true]{background:var(--fg);color:white}
.tabs button:hover:not([aria-pressed=true]){color:var(--fg);background:#e1eaea}
#readout{font-size:19px;font-weight:650;letter-spacing:-.03em}
.profiles{display:grid;grid-template-columns:repeat(3,1fr);gap:12px;margin:18px 0 15px}
.profiles button{border:1px solid var(--border);border-radius:11px;display:block;padding:12px 16px;text-align:left;min-width:0}
.profiles button:hover{border-color:var(--color)}
.profiles button[aria-pressed=false]{color:#64808a;background:#f8fafa}
.title{font-size:14px;font-weight:650;gap:9px}
.swatch{width:23px;height:0;border-top:3px solid var(--color);display:inline-block;vertical-align:middle}
.dashed{border-top-style:dashed}
.tick{width:17px;height:17px;border-radius:5px;border:1px solid #82979f;font-size:13px;font-weight:bold;text-align:center;
  display:grid;place-items:center;line-height:15px}
[aria-pressed=true] .tick{color:white;background:var(--color);border-color:var(--color)}
[aria-pressed=true] .tick:before{content:'✓'}
.value{display:block;font-size:clamp(22px,2.1vw,27px);letter-spacing:-.03em;font-weight:650;line-height:1.6;color:var(--color)}
.value small{font-size:.68em;font-weight:550}
[aria-pressed=false] .value{color:#647982}
.cap{display:block;color:var(--muted);font-size:12px}
.bar{font-size:12px;color:var(--muted);font-weight:600}
#chart{width:100%;height:300px;display:block;touch-action:pan-y;cursor:crosshair}
#chart text{font:12px system-ui,sans-serif;fill:var(--muted)}
#slider{width:100%;margin:0;display:block;height:22px;accent-color:var(--accent)}
#help{font-size:14px;margin-top:15px;min-height:3em;border-top:1px solid var(--grid);padding-top:12px}
.compare{margin:0 4px}
table{border-collapse:collapse;width:100%;font-size:14px;margin:10px 0}
td,th{text-align:right;border-bottom:1px solid var(--border);padding:9px 5px;font-weight:500}
th{font-size:12px;color:var(--muted);font-weight:600}
td:first-child,th:first-child{text-align:left;font-weight:650}
td .swatch{margin-right:9px}
footer{font-size:13px;margin:17px 4px;line-height:1.65;color:var(--muted)}
footer b{color:var(--fg)}
@media(max-width:820px){
  main{padding:18px}.box{padding:17px}.tabs button{padding:7px 10px}.value{font-size:20px}
  .profiles button{padding:10px}.profiles{gap:7px}
}
@media(max-width:710px){
  main{padding:14px 11px}header{padding-bottom:12px}.brand{gap:7px}.brand span{display:none}
  h1{margin-top:19px}.box{padding:12px 10px 14px;margin:17px 0}p{font-size:14px}
  .head{align-items:stretch;flex-direction:column;gap:9px}#readout{text-align:center;font-size:17px}
  .tabs{justify-content:space-between;gap:0}.tabs button{font-size:12px;padding:7px 5px;flex:auto}
  .profiles{gap:5px;margin:9px 0 13px}.profiles button{padding:7px 6px}
  .title{font-size:12px;gap:4px}.swatch{width:13px}.tick{height:14px;width:14px;font-size:10px;line-height:11px}
  .value{font-size:clamp(13px,3.9vw,19px);padding:5px 0;line-height:1.3;min-height:2em}
  .cap{font-size:10px}.cap span{display:none}#chart{height:265px}#chart text{font-size:10px}
  #help{font-size:13px}.compare{margin:0}th,td{padding:7px 3px;font-size:11px}
  td:first-child,th:first-child{width:18%}td .swatch{display:none}footer{font-size:12px}
}
@media(max-width:380px){.tabs button{font-size:11px;padding:8px 3px}.value{font-size:13px}.tick{display:none}td,th{font-size:10px}}
@media print{main{padding:0}.box{break-inside:avoid;box-shadow:none}#slider{display:none}}
</style>
</head>
<body>
<main>
<header>
<div class="brand">
<svg viewBox="0 0 32 32" width="31" height="31" aria-hidden="true">
<rect x="0" y="0" width="32" height="32" rx="8" fill="#086d64"/>
<path d="M6 14v4m5-9v14m5-18v22m5-16v10m5-7v4" stroke="white" stroke-width="2.6" stroke-linecap="round"/>
</svg>
<b>cl48</b><span>Filter measurements</span>
</div>
<div class="rate">48 kHz &nbsp;→&nbsp; 44.1 kHz</div>
</header>
<h1>Latency and frequency response</h1>
<p>HiFi preserves the band through 20 kHz with 71.9 µs of delay at 1 kHz. Fast uses 64 taps and passes audio through 18 kHz.</p>
<section class="box" aria-label="Interactive filter measurements">
<div class="head">
<div class="tabs" role="group" aria-label="Measurement">
<button data-key="delay">Group delay</button><button data-key="gain">Gain</button>
<button data-key="ripple">Ripple</button><button data-key="alias">Aliasing</button>
<button data-key="impulse">Impulse</button>
</div>
<output id="readout" for="slider"></output>
</div>
<div class="profiles" id="profiles" role="group" aria-label="Toggle profiles"></div>
<div class="bar"><span id="ylabel"></span><span id="xlabel"></span></div>
<svg id="chart" role="img"></svg>
<div id="track"><input type="range" id="slider"></div>
<p id="help"></p>
</section>
<section class="compare">
<h2>Measured trade-offs</h2>
<table aria-label="Summary by filter">
<thead><tr><th>Profile</th><th>Passband<br>edge</th><th>Delay at<br>1 kHz</th><th>Delay at<br>edge</th><th>Max gain<br>error</th><th>Worst<br>alias</th></tr></thead>
<tbody id="rows"></tbody>
</table>
</section>
<footer>
<b>Method.</b> The C converter processed isolated impulses at 160 input alignments to recover all 147 filter phases.
The summary and alias plot use 1 Hz intervals. Other frequency plots use 10 Hz intervals.
Delay covers the filter alone. Callback buffering, computation, device queues and scheduling add latency.
</footer>
<noscript>Enable JavaScript to explore the measured curves offline.</noscript>
</main>
<script>
'use strict';
const profiles = __CL48_DATA__;
const $ = id => document.getElementById(id);
const colors = ['#b94819','#007366','#5555b8'];
const visible = [true,true,true];
const options = {
  delay:{lo:0,hi:20000,step:10,start:1000,y:[50,100,200,500,1000,2000],unit:'µs',digits:1,
    label:'Group delay (µs, log scale)',
    help:'Fast and HiFi minimize delay at low frequencies. Delay increases toward their passband edges. Linear keeps every passband frequency aligned at 1.500 ms.'},
  gain:{lo:0,hi:24000,step:10,start:20000,y:[-140,-120,-100,-80,-60,-40,-20,0],unit:'dB',digits:2,
    label:'Total gain (dB)',
    help:'Gain includes the carrier and all images for a unit complex tone. The shaded region begins at the 22.05 kHz output Nyquist limit. HiFi and Linear nearly coincide.'},
  ripple:{lo:0,hi:20000,step:10,start:10000,y:[-2,-1,0,1,2],unit:'mdB',digits:3,
    label:'Carrier gain (mdB)',
    help:'This view magnifies passband variation. One millidecibel (mdB) is 0.001 dB. Each line ends at the specified passband edge. HiFi and Linear nearly coincide.'},
  alias:{lo:22050,hi:24000,step:1,start:22050,y:[-135,-125,-115,-105,-95,-85],unit:'dB',digits:2,
    label:'Aliased output (dB)',
    help:'Above the output Nyquist limit, any residual energy can fold into the audible band. These levels include all images for a unit complex tone. Lower is better.'},
  impulse:{lo:0,hi:140,step:1,start:4,y:[-0.5,-0.25,0,0.25,0.5,0.75,1],unit:'',digits:4,
    label:'Output amplitude',
    help:'A single unit impulse at input frame zero reveals the response sampled at 44.1 kHz. The peak depends on input alignment. A peak time and a group delay measure different properties.'},
};
const chart=$('chart'), slider=$('slider');
let key, config, pos, X, Y, width, left, right, bottom;
function swatch(i){
  return '<span class="swatch '+(i===2?'dashed':'')+'" style="--color:'+colors[i]+'"></span>';
}
profiles.forEach((p,i)=>{
  const b=document.createElement('button');
  b.style.setProperty('--color',colors[i]);
  b.setAttribute('aria-label','Show '+p.name);
  b.innerHTML='<span class="line"><span class="title">'+swatch(i)+p.name+
    '</span><span class="tick"></span></span><span class="value" id="val'+i+'"></span>'+
    '<span class="cap">'+p.edge/1000+' kHz<span> · '+p.taps+' taps</span></span>';
  b.onclick=()=>{
    if(visible[i] && visible.filter(Boolean).length===1) visible.fill(true);
    else visible[i]=!visible[i];
    draw();
  };
  $('profiles').append(b);
  const us=value=>value.toFixed(1)+' µs';
  const cells=[swatch(i)+p.name,p.edge/1000+' kHz',us(p.delay[100]),us(p.delay.at(-1)),
    p.rippleMax.toFixed(5)+' dB',p.worst.toFixed(1)+' dB'];
  $('rows').insertAdjacentHTML('beforeend','<tr>'+cells.map(v=>'<td>'+v+'</td>').join('')+'</tr>');
});
function select(next){
  key=next;config=options[key];pos=config.start;
  for(const b of document.querySelectorAll('.tabs button')) b.setAttribute('aria-pressed',b.dataset.key===key);
  $('ylabel').textContent=config.label;
  $('xlabel').textContent=key==='impulse'?'Output frame':'Input frequency (kHz)';
  $('help').textContent=config.help;
  slider.min=config.lo;slider.max=config.hi;slider.step=config.step;
  slider.setAttribute('aria-label',key==='impulse'?'Output frame':'Input frequency in Hertz');
  chart.setAttribute('aria-label',config.label+' by '+$('xlabel').textContent.toLowerCase()+'. '+config.help);
  draw();
}
function move(at){
  const c=config;
  const n=Math.round((Math.max(c.lo,Math.min(at,c.hi))-c.lo)/c.step);
  pos=c.lo+n*c.step;
  slider.value=pos;
  const desc=key==='impulse'?'Frame '+pos+' · '+(pos*1e6/44100).toFixed(2)+' µs':
    pos.toLocaleString('en-US')+' Hz';
  $('readout').textContent=desc;
  let marks='<line x1="'+X(pos)+'" x2="'+X(pos)+'" y1="16" y2="'+bottom+'" stroke="#68818b" stroke-dasharray="3 4"/>';
  let spoken=desc;
  profiles.forEach((p,i)=>{
    const value=p[key][n], available=value!==undefined,el=$('val'+i);
    const digits=key==='gain' && Math.abs(value)<0.01?4:c.digits;
    const formatted=available?value.toFixed(digits).replace(/^-0\.(0+)$/,'0.$1'):'';
    el.innerHTML=!visible[i]?'Hidden':!available?'Out of band':
      formatted+' <small>'+c.unit+'</small>';
    if(!visible[i]) return;
    spoken+=', '+p.name+' '+el.textContent;
    if(available) marks+='<circle cx="'+X(pos)+'" cy="'+Y(value)+'" r="'+(i===1?5.5:4)+'" fill="'+colors[i]+'" stroke="white" stroke-width="1.5"/>';
  });
  slider.setAttribute('aria-valuetext',spoken);
  $('cursor').innerHTML=marks;
}
function draw(){
  const c=config, h=chart.clientHeight;
  width=chart.clientWidth;
  const narrow=width<570;
  left=narrow?34:47;right=width-(narrow?14:19);bottom=h-26;
  $('track').style.margin='0 '+(width-right-8)+'px 0 '+(left-8)+'px';
  const map=key==='delay'?Math.log:t=>t;
  const low=map(c.y[0]), high=map(c.y.at(-1));
  X=t=>left+(t-c.lo)/(c.hi-c.lo)*(right-left);
  Y=v=>bottom-(map(v)-low)/(high-low)*(bottom-16);
  let html='';
  const line=(a,b,d,e,color)=>'<path d="M'+a+' '+b+'L'+d+' '+e+'" stroke="'+color+'"/>';
  const text=(x,y,txt,align)=>'<text x="'+x+'" y="'+y+'" text-anchor="'+align+'">'+txt+'</text>';
  if(key==='gain')html+='<rect x="'+X(22050)+'" y="16" width="'+(right-X(22050))+'" height="'+(bottom-16)+'" fill="#eef3f7"/>';
  c.y.forEach(v=>{
    html+=line(left,Y(v),right,Y(v),v===0?'#a8b8be':'#e0e8e8');
    html+=text(left-7,Y(v)+4,v,'end');
  });
  const ticks=key==='alias'?(narrow?[22050,22500,23000,23500,24000]:[22050,22250,22500,22750,23000,23250,23500,23750,24000]):null;
  const divisions=key==='gain'?(narrow?4:8):key==='impulse'?7:(narrow?5:10);
  for(const v of ticks||Array.from({length:divisions+1},(_,i)=>c.hi*i/divisions)){
    html+=line(X(v),16,X(v),bottom,'#e7eded')+text(X(v),bottom+18,key==='impulse'?v:v/1000,'middle');
  }
  profiles.forEach((p,i)=>{
    const button=$('profiles').children[i];
    button.setAttribute('aria-pressed',visible[i]);
    if(!visible[i])return;
    const points=p[key].map((v,n)=>X(c.lo+n*c.step).toFixed(2)+','+Y(v).toFixed(2));
    html+='<polyline fill="none" stroke="'+colors[i]+'" stroke-width="'+(i===1?3.2:2.1)+'" stroke-linejoin="round" '+
      (i===2?'stroke-dasharray="6 4" ':'')+'points="'+points.join(' ')+'"/>';
    if(key==='impulse') p[key].forEach((v,n)=>{
      if(Math.abs(v)>0.01)html+='<circle cx="'+X(n)+'" cy="'+Y(v)+'" r="2.3" fill="'+colors[i]+'"/>';
    });
  });
  chart.innerHTML=html+'<g id="cursor"></g>';
  move(pos);
}
function point(e){
  const x=e.clientX-chart.getBoundingClientRect().left;
  move(config.lo+(config.hi-config.lo)*(x-left)/(right-left));
}
chart.onpointerdown=point;
chart.onpointermove=e=>{if(e.buttons)point(e)};
slider.oninput=()=>move(Number(slider.value));
document.querySelectorAll('.tabs button').forEach(b=>b.onclick=()=>select(b.dataset.key));
select('delay');
new ResizeObserver(draw).observe(chart);
</script>
</body>
</html>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare against the saved HTML")
    args = parser.parse_args()
    page = HTML.replace("__CL48_DATA__", data())
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != page:
            raise SystemExit("response.html is stale")
        print("Verified response.html")
    else:
        OUTPUT.write_text(page, encoding="utf-8")
        print("Built response.html")


if __name__ == "__main__":
    main()
