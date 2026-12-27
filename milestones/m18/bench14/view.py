"""Build the standalone M14 explorer from only the two summary arrays."""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PAGE=HERE.parent/"Performance.html"
TEMPLATE=r'''<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>CLean M14 · Scalar map performance</title>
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
.panes{margin-top:17px;gap:20px}
.pane{min-width:0}
.legend{padding:0 2px 5px}
.key{gap:12px;font-size:12px;font-weight:600;margin-top:10px}
.key span:before{display:inline-block;content:"";width:11px;height:9px;border-radius:2px;margin-right:5px;background:var(--fill)}
.m13{--fill:#687c8c}.locked{--fill:#cc8240}.m14{--fill:#007a6b}
.group{display:grid;grid-template-columns:36px 1fr;gap:8px;padding:10px 4px;margin:2px 0;border:1px solid transparent;width:100%;border-top-color:#e3ebe6;background:white;text-align:left;align-items:center}
.group.selected,.group:hover{background:#eff9f4;border-color:#75ad9f;color:var(--ink)}
.w{text-align:center;font:700 16px var(--mono)}
.w small{display:block;font:10px system-ui,sans-serif}
.bar{display:grid;grid-template-columns:1fr 57px;align-items:center;gap:4px;font:12px/1.5 var(--mono);text-align:right}
.bar.m14{font-weight:bold;color:#006855}
.track{height:9px;background:#e8eeeb;border-radius:2px;overflow:hidden}
.track i{display:block;height:100%;background:var(--fill);border-radius:2px}
.side{display:grid;grid-template-columns:1.48fr 1fr 1fr;gap:7px 4px;align-items:center;font-size:12px;color:#d6ece5}
.side b{text-align:right;font:600 12px var(--mono);color:white;white-space:nowrap}
.side .tag{text-align:right;font-size:10px}
.note{font-size:13px;margin-top:12px;line-height:1.5}
.band{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:18px;margin-top:14px}
.band p{font-size:13px;line-height:1.6;margin-top:6px;color:var(--dim)}
footer{margin:16px 4px}
summary{cursor:pointer;font-weight:650;color:var(--green)}
footer p{margin:7px 0}
@media(max-width:900px){.layout{grid-template-columns:1fr}.side{font-size:14px}.side b{font-size:14px}.scores{max-width:410px}.filters{justify-content:start;gap:14px 20px}}
@media(max-width:575px){main{padding:17px 11px}.block{padding:14px}.panes,.band{grid-template-columns:1fr}.choices button{padding:8px 10px}.key{gap:7px;font-size:11px}.bar{font-size:12px}.side,.side b{font-size:12px}.group{padding:8px 3px}.tag{font-size:10px}.filters{margin:13px 0}.strap{gap:4px}#reset{padding:6px 10px}}
</style>
<main>
<div class="strap"><span class="tag">CLean &nbsp; / &nbsp; M14 &nbsp; / &nbsp; Performance</span><button id="reset">Reset</button></div>
<h1>When does removing the read lock pay off?</h1>
<p class="muted">Compare scalar reads and overwrites on one shared, 16-shard map. Both experiments used the same inputs and binary.</p>
<div class="block filters flex">
<div><label id="tl">Key distribution</label><div role="group" aria-labelledby="tl" class="choices" id="traffic"><button value="uniform">Uniform</button><button value="hot">One hot key</button></div></div>
<div><label id="rl">Read share</label><div role="group" aria-labelledby="rl" class="choices" id="reads"><button value="100">100%</button><button value="99">99%</button><button value="80">80%</button><button value="0">0%</button></div></div>
<div><label for="metric">Compare</label><select id="metric"><option value="mops">Throughput</option><option value="read_p99_ns">Read p99</option><option value="put_p99_ns">Write p99</option><option value="read_p50_ns">Read median</option><option value="put_p50_ns">Write median</option></select></div>
<div><label for="workers">Focus</label><select id="workers"><option value="1">1 worker</option><option value="2">2 workers</option><option value="4">4 workers</option><option value="8" selected>8 workers</option></select></div>
</div>
<div class="layout">
<section class="block">
<h2 id="title"></h2><small id="caption"></small>
<div class="key"><span class="m13">M13 mutex</span><span class="locked">M14 with mutex</span><span class="m14">M14 lock-free reads</span></div>
<div id="plots" class="panes"></div>
<small>Choose a worker count in either chart to compare the paired trials.</small>
</section>
<aside class="block dark" id="detail" aria-live="polite"></aside>
</div>
<div class="block band"><section><div class="tag">Reading the controls</div><p id="takeaway"></p></section><section><div class="tag">About these timings</div><p>Each block runs 160,000 operations on 49,152 existing keys. About 5% of reads miss. Prefill, resizing, reclamation, external queues and batch dispatch are outside the timed interval.</p></section></div>
<footer><details><summary>Methods, units and limitations</summary>
<p>Throughput is the median aggregate rate over 12 measured rounds. The read and write latency distributions pool exact nanosecond samples over six additional instrumented rounds. They include the clock overhead. Each worker waits for a call to finish before making another. A dash means that operation was absent.</p>
<p>The three builds ran in all six possible orders in each six-round cycle. M14 speedups are medians of ratios paired within rounds. Dividing the displayed throughput medians may give another value. The p10–p90 range shows measured variation. Wins count faster throughput rounds. A ratio below 1 means lower throughput.</p>
<p>M13 uses separate arrays and a shard mutex. The M14 control surrounds the new read path with that mutex. Both M14 variants use the same writer code. Only scalar reads in production M14 avoid the mutex.</p>
<p>Workers pinned to one shared AMD EPYC 9V74 host could be delayed or descheduled. Every measured trial is included. The data come from the two archived sweeps in bench14/results.json and bench14/replication.json.</p>
</details></footer>
</main>
<script>
const db=__DATA__;
const $=id=>document.getElementById(id);
const methods=['m13','locked','m14'];
const names=['M13','Locked M14','M14'];
const fmt=(n,ratio=false)=>n==null?'—':ratio?n.toFixed(2)+'×':n.toLocaleString('en-US');
let t='uniform',r=100;
function update(){
 const w=+$('workers').value, metric=$('metric');
 for(const b of $('traffic').children)b.setAttribute('aria-pressed',b.value===t);
 for(const b of $('reads').children)b.setAttribute('aria-pressed',+b.value===r);
 for(const b of metric.options)b.disabled=(r===0&&b.value.startsWith('read'))||(r===100&&b.value.startsWith('put'));
 if(metric.selectedOptions[0].disabled)metric.value='mops';
 const key=metric.value, rate=key==='mops';
 const runs=db.map(rows=>rows.filter(row=>row.traffic===t&&row.read_pct===r));
 const max=Math.max(...runs.flat().flatMap(row=>methods.map(m=>row[m+'_'+key])));
 $('title').textContent=rate?'Throughput · million requests/s':metric.selectedOptions[0].text+' · nanoseconds';
 $('caption').textContent=(rate?'Higher is faster.':'Lower is faster.')+' Both charts use the same linear scale.';
 $('plots').innerHTML=runs.map((rows,j)=>'<div class="pane"><div class="legend">'+(j?'Replication':'First run')+'</div>'+rows.map(row=>{
   const values=methods.map(m=>row[m+'_'+key]),f=v=>rate?v.toFixed(2):fmt(v);
   return '<button class="group '+(row.workers===w?'selected':'')+'" aria-pressed="'+(row.workers===w)+'" value="'+row.workers+'" aria-label="'+row.workers+' workers. '+values.map((v,i)=>names[i]+' '+f(v)).join(', ')+'"><span class="w">'+row.workers+'<small>'+(row.workers===1?'worker':'workers')+'</small></span><span>'+values.map((v,i)=>'<span class="bar '+methods[i]+'"><span class="track"><i style="width:'+(v*100/max)+'%"></i></span>'+f(v)+'</span>').join('')+'</span></button>';
 }).join('')+'</div>').join('');
 const focus=runs.map(a=>a.find(x=>x.workers===w));
 const line=(label,f)=>'<span>'+label+'</span>'+focus.map(x=>'<b>'+f(x)+'</b>').join('');
 $('detail').innerHTML='<div class="tag">Throughput · '+w+' worker'+(w===1?'':'s')+'</div><h2 style="margin-top:8px">M14 compared with M13</h2><div class="scores">'+focus.map((x,i)=>'<div><small>'+(i?'Replication':'First run')+'</small><div class="score">'+fmt(x.speedup,true)+'</div></div>').join('')+'</div><small>Median paired throughput ratio</small><hr><div class="side"><span></span><span class="tag">First</span><span class="tag">Repeat</span>'+
 line('Wins vs M13',x=>x.wins+' / 12')+line('p10 ratio',x=>fmt(x.p10_speedup,true))+line('p90 ratio',x=>fmt(x.p90_speedup,true))+line('vs locked M14',x=>fmt(x.vs_locked,true))+line('vs 1 M14 worker',x=>fmt(x.m14_vs_one,true))+'</div><hr><div class="side"><span class="tag">M14 p99</span><span class="tag">First</span><span class="tag">Repeat</span>'+line('Read, ns',x=>fmt(x.m14_read_p99_ns))+line('Write, ns',x=>fmt(x.m14_put_p99_ns))+'</div><p class="note">Ratios above 1 favor M14. Wins compare the same worker count within each round.</p>';
 $('takeaway').textContent=r===0?'All operations overwrite existing values. Writers still acquire a mutex. Both M14 builds use the same write path, so differences between them indicate measurement variability.':t==='hot'?(r===80?'With 20% hot overwrites, one M14 worker handled more requests than eight. Compare write p99 at eight workers to see where contention remains.':'About 90% of accesses to existing keys use a single key. The locked control shows how serialization changes throughput on this concentrated workload.'):(r===80?'With 20% overwrites, M14 beats M13 at eight workers but gains much less over one M14 worker. Compare the two ratios to separate implementation gains from scaling.':'The locked M14 control uses the same layout and read loop as M14. Comparing those two builds isolates the read mutex more closely than comparing M13 and M14 alone.');
}
$('traffic').onclick=e=>{if(e.target.tagName==='BUTTON'){t=e.target.value;update()}};
$('reads').onclick=e=>{if(e.target.tagName==='BUTTON'){r=+e.target.value;update()}};
$('plots').onclick=e=>{const b=e.target.closest('button');if(b){const i=[...document.querySelectorAll('.group')].indexOf(b);$('workers').value=b.value;update();document.querySelectorAll('.group')[i].focus({preventScroll:true})}};
$('workers').onchange=$('metric').onchange=update;
$('reset').onclick=()=>{t='uniform';r=100;$('metric').value='mops';$('workers').value='8';update()};
update();
</script>
</html>
'''

def render():
    data=[json.loads((HERE/name).read_bytes())["results"] for name in ("results.json","replication.json")]
    for rows in data:
        keys={(r["traffic"],r["read_pct"],r["workers"]) for r in rows}
        if len(rows)!=32 or len(keys)!=32:
            raise ValueError("incomplete M14 summary")
        rows.sort(key=lambda r:r["workers"])
    return TEMPLATE.replace("__DATA__",json.dumps(data,separators=(",",":"),allow_nan=False))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    if p.parse_args().check:
        if PAGE.read_text()!=render():
            raise ValueError("performance view differs from archives")
        print("Performance viewer reproduces 64 matched summaries")
    else:
        PAGE.write_text(render())
