"""Build the standalone M16 explorer from two archived summaries and allocation diagnostics."""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PAGE=HERE/"Performance.html"
TEMPLATE=r'''<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>CLean M16 · Incremental growth</title>
<style>
:root{--paper:#f4f6f3;--ink:#142d32;--dim:#52676c;--line:#d5dfdb;--green:#007a6b;--wash:#d9f3e8;--orange:#ad551c;--mono:"SFMono-Regular",Consolas,"Liberation Mono",monospace}
*{box-sizing:border-box}
body{margin:0;color:var(--ink);background:var(--paper);font:15px/1.45 system-ui,sans-serif;letter-spacing:-.01em}
main{max-width:1160px;margin:auto;padding:26px 22px}
h1,h2,p{margin:0}
h1{font-size:clamp(28px,3.3vw,42px);font-weight:730;letter-spacing:-.045em;line-height:1.12;margin:16px 0 8px}
h2{font-size:18px;letter-spacing:-.025em}
small,.muted,footer{color:var(--dim)}
small,footer{font-size:13px}
.strap,.flex,.choices,.key{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
.strap,.flex{justify-content:space-between}
.tag,label,.legend{font:700 11px/1.3 var(--mono);letter-spacing:.1em;text-transform:uppercase}
.strap,.tag{color:var(--green)}
label{display:block;color:var(--dim);margin-bottom:7px}
button,select{font:inherit;font-size:13px;font-weight:600;border:1px solid #bfd0c9;background:white;border-radius:8px;padding:8px 12px;cursor:pointer;color:var(--ink);touch-action:manipulation}
button:hover:enabled,select:hover{border-color:var(--green);background:#e8f8f2;color:#15554e}
:focus-visible{outline:3px solid #4286c7;outline-offset:2px}
button[aria-pressed=true]{background:var(--green);color:#fff;border-color:var(--green)}
.choices{gap:5px}
.block{background:white;border:1px solid var(--line);border-radius:16px;padding:19px;min-width:0}
.filters{margin:18px 0 14px}
.layout{display:grid;grid-template-columns:minmax(0,2.1fr) minmax(298px,1fr);gap:14px}
.dark{background:#103d3c;color:#f7fffa;border-color:#103d3c}
.dark .tag{color:#95edcf}
.dark small{color:#c1ddd5}
.dark hr{border:0;border-top:1px solid #426664;margin:17px 0}
.scores,.panes{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.scores{margin:16px 0 10px}
.score{font:700 clamp(24px,2.6vw,35px)/1.3 var(--mono);letter-spacing:-.05em}

.pane{min-width:0}
.legend{padding:0 2px 5px}
.key{gap:12px;font-size:12px;font-weight:600;margin-top:10px}
.key span:before{display:inline-block;content:"";width:11px;height:9px;border-radius:2px;margin-right:5px;background:var(--fill)}
.m15{--fill:#728591}.m16{--fill:#007a6b}
.f0{--fill:#7b91a1}.f1{--fill:#a35caa}.f2{--fill:#dc902b}.f3{--fill:#017b6e}.f4{--fill:#c04e32}
.note{font-size:13px;margin-top:10px;line-height:1.5}
.pair{display:grid;grid-template-columns:80px 1fr;align-items:center;gap:12px;margin:16px 0}
.bar{display:grid;grid-template-columns:22px 1fr 100px;align-items:center;gap:6px;font:600 13px/1.9 var(--mono);text-align:right}
.bar em{font:11px system-ui,sans-serif;color:var(--dim);text-align:left}
.track{height:13px;background:#e8eeeb;border-radius:3px;overflow:hidden;display:flex}
.track i{display:block;background:var(--fill)}
.m16{color:#006855}
.meta{display:grid;grid-template-columns:auto 1fr 1fr;gap:6px 10px;font-size:13px;margin:12px 0 0;align-items:center}
.meta b{text-align:right;font:600 13px var(--mono)}
.meta b.tag{font-size:11px}
.meta .muted{text-align:right;font:500 12px var(--mono)}
.meta .mark{font-weight:700}
#compare{border-top:1px solid var(--line);padding-top:14px}
#compare>:nth-child(n+4):nth-child(-n+6){color:#006855;font-weight:bold}
.dark .meta{color:#d6ece5}
.dark .meta b{color:white}
.dark .meta .tag{color:#95edcf}
.dark .note{color:#c1ddd5}
.scores b{display:block}
.extra{margin-top:14px}
#tails{margin-top:8px}
#tails .panes{gap:22px}
#tails .bar{grid-template-columns:40px 1fr 48px}
#tails .meta{margin-top:10px;padding-top:12px;border-top:1px solid var(--line)}
#tails .meta span{font-size:12px}
#tails .meta .tag{color:#306a63}
#memory .bar{grid-template-columns:40px 1fr 63px}
.mem{background:#e9f6f0;border:1px solid #b4d9cb;border-radius:12px;padding:15px}
.mem h3{margin:10px 0}
.mem .tag{font-size:11px}
.mem .track{background:#d0e5df}
.range{display:flex;align-items:center;gap:13px}
input[type=range]{flex:1;accent-color:var(--green);min-width:50px}
.summary{margin:14px 0 0}
summary{cursor:pointer;font-weight:650;color:var(--green)}
footer{margin:18px 4px 2px}
footer p{margin:9px 0}
@media(max-width:960px){.layout{grid-template-columns:1fr}.scores{max-width:420px}.filters{justify-content:start;gap:14px 20px}}
@media(max-width:690px){main{padding:17px 11px}.block{padding:14px}.panes{grid-template-columns:1fr}.choices button{padding:8px 10px}.bar{font-size:12px;grid-template-columns:16px 1fr 100px}.pair{grid-template-columns:1fr;gap:5px}.meta,.meta b{font-size:12px}.meta{column-gap:6px}.tag{font-size:10px}.filters{margin:13px 0}.strap{gap:4px}#reset{padding:6px 10px}.pair small{margin-left:6px}.pair br{display:none}.range{gap:4px}.mem{padding:10px}.mem .tag{font-size:10px}.key{gap:6px 12px}}
</style>
<main>
<div class="strap"><span class="tag">CLean &nbsp; / &nbsp; M16 &nbsp; / &nbsp; Performance</span><button id="reset">Reset</button></div>
<h1>Which inserts get faster during a resize?</h1>
<p class="muted">One writer grows a map from 8,192 to 196,608 keys. Compare inserts that publish a new table with all inserts.</p>
<div class="block filters flex">
<div><label id="wl">Workload</label><div role="group" aria-labelledby="wl" class="choices" id="load"><button value="7">7 readers + collector</button><button value="0">Writer only</button></div></div>
<div><label id="sl">Shards</label><div role="group" aria-labelledby="sl" class="choices" id="shards"><button value="1">1</button><button value="16">16</button></div></div>
<div><label for="metric">Compare</label><select id="metric">
<optgroup label="Inserts that publish a new root"><option value="publish_q5000_ns">Publication median</option><option value="publish_q9900_ns">Publication p99</option><option value="publish_max_ns">Publication maximum</option></optgroup>
<optgroup label="Every insert"><option value="put_q5000_ns">Insert median</option><option value="put_q9900_ns">Insert p99</option><option value="put_q9990_ns">Insert p99.9</option><option value="put_q9999_ns">Insert p99.99</option><option value="put_max_ns">Slowest insert</option><option value="put_max_median_ns">Median trial maximum</option></optgroup>
<optgroup label="Throughput and storage"><option value="write_mps">Insert throughput</option><option value="read_mps">Read throughput</option><option value="read_q9900_ns">Read p99</option><option value="peak">Peak memory</option><option value="final">After collection</option></optgroup>
</select></div>
<div><label for="unit">Time unit</label><select id="unit"><option value="1000">µs</option><option value="1">ns</option><option value="1000000">ms</option></select></div>
</div>
<div class="layout">
<div class="block">
<h2 id="title"></h2>
<p class="note muted" id="caption"></p>
<div id="plots"></div>
<div class="meta" id="compare"></div>
<p class="note muted" id="tip"></p>
</div>
<div class="block dark" id="detail" aria-live="polite"></div>
</div>
<div class="block extra">
<div class="flex"><h2>Where did slow inserts occur?</h2><div class="choices" role="group" aria-label="Minimum insert duration" id="threshold">
<button value="10">≥10 µs</button><button value="50">≥50 µs</button><button value="100">≥100 µs</button><button value="1000">≥1 ms</button>
</div></div>
<p class="note muted" id="count"></p>
<div class="key"><span class="f0">Ordinary</span><span class="f1">Reserve</span><span class="f2">Initialize</span><span class="f3">Copy</span><span class="f4">Publish</span></div>
<div id="tails"></div>
<p class="note muted">M15 migrates the entire table at publication. M16 reserves the successor earlier, then initializes or copies a slice on later inserts. The final transfer is counted under Publish. The bars use a common scale across runs.</p>
</div>
<div class="block extra panes" id="memory">
<div>
<span class="tag">Separate single-shard experiment</span>
<h2 style="margin-top:8px">How much memory stays allocated?</h2>
<p class="note muted">Move between checkpoints at publication and one insert later. Each measurement follows a complete collection with no readers. The active table has the same size in both builds.</p>
<p class="note muted">M16 can hold a private successor after the sweep. The amount shown is requested storage, including untouched pages. Physical memory use may differ.</p>
</div>
<div class="mem">
<div class="flex"><span class="tag">After collection · MB</span><span class="tag" id="moment"></span></div>
<h3 id="keys"></h3>
<div id="checkpoint"></div>
<div class="range"><button id="minus" aria-label="Previous checkpoint">−</button><input type="range" aria-label="Memory checkpoint" min="0" max="10" value="9" id="where"><button id="plus" aria-label="Next checkpoint">+</button></div>
</div>
</div>
<footer><details><summary>Measurement details and limits</summary>
<p>Runs A and B used different balanced schedules on one shared x86-64 host. A round pairs both providers with the same stream of distinct keys. Throughput and latency used separate passes. Every measured round is included. The writer never waited for a reader barrier after starting.</p>
<p>Each reader held its own guard for 64 lookups, including about 5% misses. The online collector responded to progress notifications every 1,024 inserts. Writer-only runs deferred collection until after the writer finished. Reader throughput depends on how long the writer took.</p>
<p>Insert times include the clock call, allocation tracking when applicable, lock waits and host delays. The displayed insert percentiles pool exact nanosecond measurements from ten trials per build and run. Publication samples are much rarer than typical calls, especially with one shard. A p99 based on 40 calls equals the maximum. Nothing here guarantees a deadline.</p>
</details></footer>
</main>
<script>
const data=__DATA__;
const $=id=>document.getElementById(id);
let width=16,workers=7,cut=100;
const fmt=x=>x.toLocaleString('en-US',{maximumFractionDigits:2});
const pct=x=>(x*100).toFixed(1)+'%';
const mb=x=>(x/1e6).toFixed(3);
const bar=(label,text,n,d,css)=>'<div class="bar '+css+'"><em>'+label+'</em><div class="track"><i style="width:'+n*100/d+'%"></i></div>'+text+'</div>';
const phases=['ordinary','reserve','init','copy','publish'];
const ph=['Ordinary','Reserve','Initialize','Copy','Publish'];
const row=(label,cells,cls='')=>'<span class="'+cls+'">'+label+'</span>'+cells.map(x=>'<b class="'+cls+'">'+x+'</b>').join('');
const run=j=>j?'B':'A';
function update(){
  for(const [id,value] of [['load',workers],['shards',width],['threshold',cut]])
    for(const b of $(id).children)b.setAttribute('aria-pressed',+b.value===value);
  for(const o of $('metric').options)o.disabled=!workers&&o.value.startsWith('read');
  if($('metric').selectedOptions[0].disabled)$('metric').value='write_mps';
  const k=$('metric').value,units=$('unit'),time=k.endsWith('_ns'),speed=k.endsWith('_mps');
  units.disabled=!time;
  const unit=time?units.selectedOptions[0].text:speed?'million ops/s':'MB requested';
  const asText=v=>speed?v.toFixed(2):!time?mb(v):units.value==='1'?fmt(v):
    (v/+units.value).toFixed(units.value==='1000'?3:6);
  const rows=data.runs.map(rr=>rr.filter(x=>x.readers===workers&&x.width===width));
  const m16=rows.map(r=>r[1]);
  const max=Math.max(...rows.flat().map(x=>x[k]));
  $('title').textContent=$('metric').selectedOptions[0].text+' · '+unit;
  $('caption').textContent=(speed?'Higher is faster.':time?'Lower is faster.':'Lower uses less memory.')+' A and B are two runs on a shared host. All bars start at zero.';
  $('plots').innerHTML=['M15','M16'].map((label,i)=>'<div class="pair"><div><b>'+label+'</b><br><small>'+(i?'Incremental':'Full copy')+'</small></div><div>'+rows.map((r,j)=>bar(run(j),asText(r[i][k]),r[i][k],max,r[i].provider)).join('')+'</div></div>').join('');
  const change=rows.map(r=>r[1][k]/r[0][k]);
  $('compare').innerHTML=row('M16 as % of M15',['Run A','Run B'],'tag')+row('Selected metric',change.map(x=>x<0.01?(x*100).toFixed(3)+'%':pct(x)));
  for(const [name,metric] of [['Insert p99','put_q9900_ns'],['Insert p99.9','put_q9990_ns'],['Insert p99.99','put_q9999_ns'],['Inserts ≥100 µs','put_ge100us']]){
    if(metric!==k)$('compare').innerHTML+=row(name,rows.map(r=>pct(r[1][metric]/r[0][metric])));
  }
  $('tip').textContent=k.startsWith('publish')?'Only '+fmt(m16[0].publish_count)+' of '+fmt(m16[0].put_count)+' inserts per run publish a new root. Select Insert p99.9 to include the rest.':k.startsWith('put')?'The graph includes every insert, even reservations, incremental transfers and publication. Scheduling delays can affect individual calls.':speed?'The bars show median rates. The panel reports median paired ratios, which can differ from ratios of medians.':time?'Each reader pays for guarding the first and last lookup in a group of 64.':'The peak includes private allocations while inserts run. After collection, the current root and any private successor remain.';
  const side=(label,f)=>row(label,m16.map(f));
  $('detail').innerHTML='<div class="tag">M16 · '+width+' shard'+(width===1?'':'s')+' · '+(workers?workers+' readers':'writer only')+'</div><h2 style="margin-top:8px">Insert throughput retained</h2><div class="scores">'+m16.map((r,i)=>'<div><small>Run '+run(i)+'</small><b class="score">'+pct(r.write_vs_m15)+'</b></div>').join('')+'</div><small>Compared with M15 within paired rounds</small><hr><div class="meta">'+row('M16','AB'.split('').map(x=>'Run '+x),'tag')+
  side('Inserts, M/s',r=>r.write_mps.toFixed(2))+(workers?side('Reads, M/s',r=>r.read_mps.toFixed(2)):'')+side('Insert p99, µs',r=>(r.put_q9900_ns/1e3).toFixed(3))+side('Insert p99.9, µs',r=>(r.put_q9990_ns/1e3).toFixed(3))+side('Peak, MB',r=>mb(r.peak))+side('Private, MB',r=>mb(r.private))+'</div><p class="note">Each run uses 10 throughput trials and 10 latency trials per build. Private MB is the unfinished successor storage at the end.</p>';
  const field=(r,p)=>r[p+'_ge'+cut+'us']||0;
  const largest=Math.max(1,...rows.flat().map(r=>field(r,'put')));
  $('count').textContent='Number of inserts taking at least '+(cut===1000?'1 ms':cut+' µs')+' out of '+fmt(m16[0].put_count)+' per build and run.';
  $('tails').innerHTML='<div class="panes">'+rows.map((rr,j)=>'<div><h3 class="tag">Run '+run(j)+'</h3>'+rr.map(r=>'<div class="bar"><em>'+r.provider.toUpperCase()+'</em><div class="track">'+phases.map((p,i)=>'<i class="f'+i+'" title="'+ph[i]+' · '+field(r,p)+'" style="width:'+field(r,p)*100/largest+'%"></i>').join('')+'</div>'+fmt(field(r,'put'))+'</div>').join('')+'<div class="meta">'+row('Phase',['M15','M16'],'tag')+phases.map((p,i)=>row(ph[i],rr.map(r=>r[p+'_count']?fmt(field(r,p)):'—'))).join('')+'</div></div>').join('')+'</div>';
}
function memory(){
  const idx=+$('where').value;
  const [n,a]=data.mem.m15[idx], b=data.mem.m16[idx][1];
  $('where').setAttribute('aria-valuetext',fmt(n)+' keys');
  $('moment').textContent=idx===10?'Mid-cycle':idx%2?'After next insert':'At publication';
  $('keys').textContent=fmt(n)+' keys';
  const top=Math.max(...Object.values(data.mem).flat().map(x=>x[1]));
  $('checkpoint').innerHTML=bar('M15',mb(a),a,top,'m15')+bar('M16',mb(b),b,top,'m16');
  $('minus').disabled=!idx;$('plus').disabled=idx===10;
}
$('load').onclick=e=>{if(e.target.tagName==='BUTTON'){workers=+e.target.value;update()}};
$('shards').onclick=e=>{if(e.target.tagName==='BUTTON'){width=+e.target.value;update()}};
$('threshold').onclick=e=>{if(e.target.tagName==='BUTTON'){cut=+e.target.value;update()}};
$('metric').onchange=$('unit').onchange=update;
$('where').oninput=memory;
$('minus').onclick=()=>{$('where').stepDown();memory()};
$('plus').onclick=()=>{$('where').stepUp();memory()};
$('reset').onclick=()=>{workers=7;width=16;cut=100;$('metric').value='publish_q5000_ns';$('unit').value='1000';$('where').value=9;update();memory()};
update();memory();
</script>
</html>
'''

def render():
    rows=[]
    for i in (1,2):
        d=json.loads((HERE/f'run{i}.json').read_bytes())
        if len(d['summary']['rows'])!=8: raise ValueError('incomplete sweep')
        rows.append(d['summary']['rows'])
    memory=json.loads((HERE/'pages.json').read_bytes())['raw']['memory']
    if any(len(v)!=11 for v in memory.values()): raise ValueError('memory checkpoints')
    return TEMPLATE.replace('__DATA__',json.dumps(dict(runs=rows,mem=memory),separators=(',',':'),allow_nan=False))

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    if cli.parse_args().check:
        if PAGE.read_text()!=render(): raise ValueError("explorer differs from data")
        print("Performance viewer reproduces 16 summaries and 22 memory measurements")
    else:
        PAGE.write_text(render())
