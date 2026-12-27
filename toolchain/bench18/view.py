"""Build the standalone M18 explorer from two archived summaries and allocation diagnostics."""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PAGE=HERE/"Performance.html"
TEMPLATE=r'''<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>CLean M18 · Delayed contiguous growth</title>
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
.m15{--fill:#728591}.m16{--fill:#496bb0}.m17{--fill:#b97225}.fast{--fill:#7453a4}.smooth{--fill:#3f8caa}.m18{--fill:#007a6b}.f5{--fill:#3862ae}
.f0{--fill:#7b91a1}.f1{--fill:#a35caa}.f2{--fill:#dc902b}.f3{--fill:#017b6e}.f4{--fill:#c04e32}
.note{font-size:13px;margin-top:10px;line-height:1.5}
.pair{display:grid;grid-template-columns:116px 1fr;align-items:center;gap:12px;margin:16px 0}
.bar{display:grid;grid-template-columns:22px 1fr 100px;align-items:center;gap:6px;font:600 13px/1.9 var(--mono);text-align:right}
.bar em{font:11px system-ui,sans-serif;color:var(--dim);text-align:left}
.track{height:13px;background:#e8eeeb;border-radius:3px;overflow:hidden;display:flex}
.track i{display:block;background:var(--fill)}
.m18{color:#006855}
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
#tails .bar{grid-template-columns:58px 1fr 54px}
#tails .meta{grid-template-columns:auto repeat(6,1fr);margin-top:10px;padding-top:12px;border-top:1px solid var(--line)}
#tails .meta span{font-size:12px}
#tails .meta .tag{color:#306a63}
#memory .bar{grid-template-columns:58px 1fr 72px}
#checkpoint{margin:6px 0 12px}
#curve{display:block;width:100%;max-width:530px;margin-top:10px}
#jumps{margin-top:10px}
#jumps button{font-size:12px;padding:6px 8px}
#baseline,#focus{margin:.6em 0;width:100%}
.dark label{color:#c1ddd5;margin:7px 0 0}
#blocks{font:600 12px/1.6 var(--mono);margin-top:10px}
@media(max-width:530px){#tails .meta b,#tails .meta span{font-size:11px}#tails .meta{column-gap:3px}.scores{gap:7px}}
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

#tails .pane th,#tails .pane td{font:12px var(--mono);text-align:right;padding:4px}
#tails .pane th:first-child,#tails .pane td:first-child{text-align:left}
#tails .pane table{border-collapse:collapse;width:100%;margin-top:15px}
#tails .pane th{color:#426155;font-weight:bold;border-bottom:1px solid var(--line)}
#tails .pane tbody tr:nth-child(even){background:#f2f7f5}
#tails .pane th,#tails .pane td{font-size:11px}
#fixed .bar{grid-template-columns:16px 1fr 76px}
#fixed .pair{margin:9px 0}
#fixed .track{height:11px}
#fixed h3{font-size:15px}
#fixed .panes{gap:28px}
#fixed{scroll-margin:10px}
#fixed .note strong{color:var(--green)}
#where{width:40px}
#where::-webkit-slider-thumb{cursor:grab}
.mem .bar{font-size:12px}
#plots .pair{padding:7px 9px;border-radius:10px;margin:8px 0}
#plots .chosen{background:#e6f6f0}
#plots .reference{background:#f4f6f7}
#compare{margin-top:12px}
select{max-width:100%}
#threshold{flex-wrap:wrap}
@media(max-width:1100px){#tails .panes{grid-template-columns:1fr}}
@media(max-width:940px){#fixed .panes{grid-template-columns:1fr}}
@media(max-width:530px){#tails .pane th,#tails .pane td{font-size:10px;padding:4px 1px}
#tails .pane th:first-child,#tails .pane td:first-child{font-size:10px}
#tails .bar{grid-template-columns:46px 1fr 54px}
#compare .tag,.dark .tag{font-size:10px}
#compare{column-gap:4px}#compare b{font-size:11px}
#fixed .pair{grid-template-columns:65px 1fr}
#fixed .pair small{display:none}
}
@media(max-width:370px){#tails .pane th,#tails .pane td{font-size:9px;padding:3px 0}}
</style>
<main>
<div class="strap"><span class="tag">CLean &nbsp; / &nbsp; M18 &nbsp; / &nbsp; Performance</span><button id="reset">Reset</button></div>
<h1>How much work should each insert do?</h1>
<p class="muted">Explore six builds, two measurement runs and three growth traces. The two numbers on each profile give the maximum cells initialized or old slots scanned per new key.</p>
<div class="block filters flex">
<div><label id="wl">Workload</label><div role="group" aria-labelledby="wl" class="choices" id="load"><button value="7">7 readers + collector</button><button value="0">Writer only</button></div></div>
<div><label for="trace">Shards · final keys</label><select id="trace"><option value="0">16 · 196,608</option><option value="1">1 · 196,608</option><option value="2">1 · 262,144</option></select></div>
<div><label for="metric">Compare</label><select id="metric">
<optgroup label="Inserts that publish a new root"><option value="publish_q5000_ns">Publication median</option><option value="publish_q9900_ns">Publication p99</option><option value="publish_max_ns">Publication maximum</option></optgroup>
<optgroup label="Every insert"><option value="put_q5000_ns">Insert median</option><option value="put_q9900_ns" selected>Insert p99</option><option value="put_q9990_ns">Insert p99.9</option><option value="put_q9999_ns">Insert p99.99</option><option value="put_q9990_median_ns">Median trial p99.9</option><option value="put_max_ns">Slowest insert</option><option value="put_max_median_ns">Median trial maximum</option></optgroup>
<optgroup label="Throughput and storage"><option value="write_mps">Insert throughput</option><option value="read_mps">Read throughput</option><option value="read_q9900_ns">Read p99</option><option value="peak">Separate peak</option><option value="private">Private storage</option><option value="final">After collection</option></optgroup>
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
<div class="block dark">
<span class="tag">Compare two builds</span>
<label for="focus">Focus</label><select id="focus"></select>
<label for="baseline">Reference</label><select id="baseline"></select>
<div id="detail" aria-live="polite"></div></div>
</div>
<div class="block extra">
<div class="flex"><h2>Where did slow inserts occur?</h2><div class="choices" role="group" aria-label="Minimum insert duration" id="threshold">
<button value="10">≥10 µs</button><button value="50">≥50 µs</button><button value="100">≥100 µs</button><button value="1000">≥1 ms</button>
</div></div>
<p class="note muted" id="count"></p>
<div class="key"><span class="f0">Ordinary</span><span class="f1">Reserve</span><span class="f2">Initialize</span><span class="f3">Copy</span><span class="f4">Publish</span><span class="f5">Segment</span></div>
<div id="tails"></div>
<p class="note muted">Reserve includes the first segment if applicable. Segment covers later inserts that attach another block. Publish includes the final transfer. M15 does all migration at publication. The bars use a common scale across runs.</p>
</div>
<div class="block extra" id="fixed">
<span class="tag">Same table size · seven readers</span>
<h2>How fast are lookups without growth?</h2>
<p class="note muted" id="fixednote"></p>
<div class="panes"><div><h3>Read throughput · million/s</h3><div id="frate"></div></div>
<div><h3>Read p99 · ns</h3><div id="fdelay"></div></div></div>
<p class="note muted" id="fixedpair"></p>
</div>
<div class="block extra panes" id="memory">
<div>
<span class="tag">Separate single-shard experiment</span>
<h2 style="margin-top:8px">How much memory stays allocated?</h2>
<p class="note muted">Each checkpoint follows a full sweep without readers. Compare requested storage in decimal MB for the map, its active table and any private successor. This run is independent of the workload controls above.</p>
<svg id="curve" viewBox="0 0 410 162" role="img" aria-label="Requested storage by number of keys"></svg>
<div class="key"><span class="m15">M15</span><span class="m16">M16</span><span class="m17">M17</span><span class="fast">64/32</span><span class="smooth">32/16</span><span class="m18">M18 · 64/16</span></div>
</div>
<div class="mem">
<div class="flex"><span class="tag">After collection · MB</span><span class="tag" id="moment"></span></div>
<h3 id="keys"></h3>
<div id="checkpoint"></div>
<div class="range"><button id="minus" aria-label="Previous checkpoint">−</button><input type="range" aria-label="Memory checkpoint" min="0" max="43" value="19" id="where"><button id="plus" aria-label="Next checkpoint">+</button></div>
<div class="choices" id="jumps"><button value="131073">Early start</button><button value="196608">Mid-cycle</button><button value="196609">32/16 starts</button><button value="212993">64/16 starts</button><button value="229377">64/32 starts</button><button value="237568">M17 half built</button><button value="262144">Publish</button></div>
<div id="blocks"></div>
</div>
</div>
<footer><details><summary>Measurement details and limits</summary>
<p>M15 builds its entire successor during publication. M16 reserves one contiguous table earlier and spreads initialization and copying across many inserts. M17 waits longer, then acquires a directory and successive segments. The three M18 profiles each reserve a full contiguous allocation at a different threshold. Their budgets apply to separate phases. The default M18 scans up to 16 old slots and initializes up to 64 cells per participating insertion.</p>
<p>Runs A and B each contain three paired rounds on one shared host. Each round uses the same keys in all six builds. Provider order is balanced across both runs. Throughput and latency use separate passes without allocation wrappers. Storage is measured in a separate instrumented pass per run. Peak storage can vary with collection timing. The single-shard curve shows the requested bytes after sweeping at each pause. Several lines overlap because the contiguous layouts use the same storage once the successor is fully allocated.</p>
<p>All growing tables started with 8,192 distinct keys. Readers in the growth test used hits from this prefill plus about 5% misses, holding a guard for 64 lookups. The collector responded to writer progress every 1,024 inserts. With a single writer and no readers the only collection after prefill came after all writes. Read-only trials instead drew hits across the entire final population.</p>
<p>Throughput uses the median of each run. Latency percentiles pool the observations of all three rounds unless labeled otherwise. The clock and thread scheduling contribute to the measured time. Each paired percentage uses the median of within-round ratios. Results here are descriptive and can vary substantially with host load. A dash marks no samples or a zero denominator. Very few insertions publish a new root, so publication p99 can equal the maximum.</p>
</details></footer>
</main>
<script>
const data=__DATA__;
const $=id=>document.getElementById(id);
let workers=7,cut=100;
const labels=['M15','M16','M17','64/32','32/16','M18'],ids=['m15','m16','m17','fast','smooth','m18'];
const desc=['Bulk copy','Early · 16/8','Segments · 64/32','M18 variant','M18 variant','Default · 64/16'];
const names=['M15 · Bulk','M16 · Early','M17 · Segmented','M18 · 64/32','M18 · 32/16','M18 · 64/16'];
for (const key of ['focus','baseline']) {
  $(key).innerHTML=names.map((s,i)=>'<option value="'+i+'">'+s+'</option>').join('');
  $(key).value=key==='focus'?'5':'2';
}
const traces=[[16,196608],[1,196608],[1,262144]];
const fmt=x=>x.toLocaleString('en-US',{maximumFractionDigits:2});
const pct=x=>(x*100).toFixed(1)+'%';
const mb=x=>(x/1e6).toFixed(3);
const bar=(label,text,n,d,css)=>'<div class="bar '+css+'"><em>'+label+'</em><div class="track"><i style="width:'+n*100/d+'%"></i></div>'+text+'</div>';
const phases=['ordinary','reserve','init','copy','publish','segment'];
const ph=['Ordinary','Reserve','Initialize','Copy','Publish','Segment'];
const row=(label,cells,cls='')=>'<span class="'+cls+'">'+label+'</span>'+cells.map(x=>'<b class="'+cls+'">'+x+'</b>').join('');
const run=j=>j?'B':'A';
function update(){
  for(const [id,value] of [['load',workers],['threshold',cut]])
    for(const b of $(id).children)b.setAttribute('aria-pressed',+b.value===value);
  for(const o of $('metric').options)o.disabled=!workers&&o.value.startsWith('read');
  if($('metric').selectedOptions[0].disabled)$('metric').value='write_mps';
  const k=$('metric').value,units=$('unit'),time=k.endsWith('_ns'),speed=k.endsWith('_mps');
  units.disabled=!time;
  const unit=time?units.selectedOptions[0].text:speed?'million ops/s':'MB requested';
  const asText=v=>speed?v.toFixed(2):!time?mb(v):units.value==='1'?fmt(v):
    (v/+units.value).toFixed(units.value==='1000'?3:6);
  const [width,end]=traces[$('trace').value],base=+$('baseline').value,ref=labels[base],refID=ids[base];
  const rows=data.runs.map(rr=>rr.filter(x=>x.readers===workers&&x.width===width&&x.limit===end));
  const focus=+$('focus').value,name=labels[focus],selected=rows.map(r=>r[focus]);
  for (const [which,other] of [['focus',base],['baseline',focus]])
    for (const o of $(which).options) o.disabled=+o.value===other;

  const max=Math.max(1,...rows.flat().map(x=>x[k]));
  $('title').textContent=$('metric').selectedOptions[0].text+' · '+unit;
  $('caption').textContent=(speed?'Higher is faster.':time?'Lower is faster.':'Lower uses less memory.')+' A and B are two runs on a shared host. All bars start at zero.';
  $('plots').innerHTML=labels.map((label,i)=>'<div class="pair '+(i===focus?'chosen':i===base?'reference':'')+'"><div><b>'+label+'</b><br><small>'+desc[i]+'</small></div><div>'+rows.map((r,j)=>bar(run(j),asText(r[i][k]),r[i][k],max,r[i].provider)).join('')+'</div></div>').join('');
  const ratio=v=>v<0.01?(v*100).toFixed(3)+'%':pct(v);
  const rate=metric=>rows.map(r=>r[base][metric]?ratio(r[focus][metric]/r[base][metric]):'—');
  $('compare').innerHTML=row(name+' as % of '+ref,['Run A','Run B'],'tag')+row('Selected metric',rate(k));
  for(const [name,metric] of [['Insert p99','put_q9900_ns'],['Insert p99.9','put_q9990_ns'],['Insert p99.99','put_q9999_ns'],['Inserts ≥100 µs','put_ge100us'],['Peak storage','peak'],['After collection','final'],['Insert rate','write_mps'],['Read rate','read_mps']]){
    if(metric!==k&&(workers||metric!=='read_mps'))$('compare').innerHTML+=row(name,rate(metric));
  }
  $('tip').textContent=k.startsWith('publish')?'Only '+fmt(selected[0].publish_count)+' of '+fmt(selected[0].put_count)+' inserts per run publish a new root. Select Insert p99.9 to include the rest.':k.startsWith('put')?'All inserts count, including allocations, partial copies and publication. Host scheduling can delay even an ordinary insertion.':speed?'Rates are medians across three trials. Read rates depend on how long the writer ran.':time?'Each reader pays for guarding the first and last lookup in a group of 64.':'Peak is a separate instrumented measurement. It includes private allocations while inserts run. After collection, the current root and any private successor remain.';
  $('tip').textContent+=' Ratios above compare the two displayed summaries. The paired measure in the green panel compares individual rounds.';
  const side=(label,f)=>row(label,selected.map(f));
  $('detail').innerHTML='<h2 style="margin-top:8px">Insert rate relative to '+ref+'</h2><div class="scores">'+selected.map((r,i)=>'<div><small>Run '+run(i)+'</small><b class="score">'+pct(r['write_vs_'+refID])+'</b></div>').join('')+'</div><small>Median of three paired throughput ratios.</small><hr><div class="meta">'+row(name,['Run A','Run B'],'tag')+
    side('Inserts, M/s',r=>r.write_mps.toFixed(2))+(workers?side('Reads, M/s',r=>r.read_mps.toFixed(2)):'')+side('Insert p99, µs',r=>(r.put_q9900_ns/1e3).toFixed(3))+side('Insert p99.9, µs',r=>(r.put_q9990_ns/1e3).toFixed(3))+side('Peak, MB',r=>mb(r.peak))+side('Private, MB',r=>mb(r.private))+'</div><hr><div class="meta">'+row('Wins over '+ref,['Run A','Run B'],'tag')+side('Faster writes',r=>r['write_wins_vs_'+refID]+'/3')+side('Lower p99',r=>r['put_q9900_wins_vs_'+refID]+'/3')+side('Lower p99.9',r=>r['put_q9990_wins_vs_'+refID]+'/3')+side('Lower maximum',r=>r['put_max_wins_vs_'+refID]+'/3')+'</div><p class="note">Wins compare individual trials within the same round. We measure throughput and latency separately.</p><p class="note">'+(end===262144?'The final insert publishes a successor in every build.':'Look at the after-collection and private storage rows to see which builds have already reserved successor storage.')+'</p>';
  const fixed=data.runs.map(rr=>rr.filter(x=>x.readers===7&&x.width===width&&x.limit===end));
  $('fixednote').textContent=fmt(end)+' keys across '+width+(width===1?' shard. ':' shards. ')+'This separate test has no writer or collector. Each read looks for a key from the entire finished table or a known miss.';
  for (const [id,metric] of [['frate','fixed_mps'],['fdelay','fixed_q9900_ns']]){
    const scale=Math.max(...fixed.flat().map(x=>x[metric]));
    $(id).innerHTML=labels.map((label,i)=>'<div class="pair"><div><b>'+label+'</b><br><small>'+desc[i]+'</small></div><div>'+fixed.map((r,j)=>bar(run(j),fmt(r[i][metric]),r[i][metric],scale,r[i].provider)).join('')+'</div></div>').join('');
  }
  $('fixedpair').innerHTML='<strong>'+name+' relative to '+ref+' in paired read throughput</strong> &nbsp; '+fixed.map((r,j)=>'Run '+run(j)+' &nbsp; '+pct(r[focus]['fixed_vs_'+refID])+' ('+r[focus]['fixed_wins_vs_'+refID]+'/3 faster)').join(' &nbsp; · &nbsp; ');
  const field=(r,p)=>r[p+'_ge'+cut+'us']||0;
  const largest=Math.max(1,...rows.flat().map(r=>field(r,'put')));
  $('count').textContent='Number of inserts taking at least '+(cut===1000?'1 ms':cut+' µs')+' out of '+fmt(selected[0].put_count)+' per build and run.';
  $('tails').innerHTML='<div class="panes">'+rows.map((rr,j)=>'<div class="pane"><h3 class="tag">Run '+run(j)+'</h3>'+rr.map(r=>'<div class="bar"><em>'+labels[ids.indexOf(r.provider)]+'</em><div class="track">'+phases.map((p,i)=>'<i class="f'+i+'" title="'+ph[i]+' · '+field(r,p)+'" style="width:'+field(r,p)*100/largest+'%"></i>').join('')+'</div>'+fmt(field(r,'put'))+'</div>').join('')+'<table><thead><tr><th>Phase</th>'+labels.map(t=>'<th>'+t+'</th>').join('')+'</tr></thead><tbody>'+phases.map((p,i)=>'<tr><td>'+ph[i]+'</td>'+rr.map(r=>'<td>'+(r[p+'_count']?fmt(field(r,p)):'—')+'</td>').join('')+'</tr>').join('')+'</tbody></table></div>').join('')+'</div>';
}
function memory(){
  const idx=+$('where').value,point=ids.map(k=>data.mem[k][idx]);
  const n=point[0][0];
  $('where').setAttribute('aria-valuetext',fmt(n)+' keys');
  $('moment').textContent=(idx+1)+' / 44';
  $('keys').textContent=fmt(n)+' keys';
  const top=Math.max(...Object.values(data.mem).flat().map(x=>x[1]));
  $('checkpoint').innerHTML=point.map((p,i)=>bar(labels[i],mb(p[1]),p[1],top,ids[i])).join('');
  $('blocks').textContent='M18 holds '+fmt(point[5][2])+' blocks including the map. '+fmt(point[5][3])+' bytes belong to its private successor.';
  $('minus').disabled=!idx;$('plus').disabled=idx===43;
  const x=k=>38+(k-131072)*358/131073,y=v=>132-119*v/top;
  const colors=['#728591','#496bb0','#b97225','#7453a4','#3f8caa','#007a6b'];
  let graph='<g font-family="system-ui,sans-serif" fill="#52676c" font-size="12">';
  for(let mb=0;mb<=50;mb+=10){
    const yy=y(mb*1e6);
    graph+='<line stroke="#d5dfdb" x1="38" x2="396" y1="'+yy+'" y2="'+yy+'"/><text x="31" text-anchor="end" y="'+(yy+4)+'">'+mb+'</text>';
  }
  graph+='<text x="38" y="152">131,072</text><text x="217" y="152" text-anchor="middle">196,608</text><text x="396" y="152" text-anchor="end">262,145</text></g>';
  graph+='<path stroke="#274146" stroke-width="1.5" stroke-dasharray="4 3" d="M'+x(n)+' 12V132"/>';
  for(const [i,id] of ids.entries()) {
    const dash=i===5?' stroke-dasharray="6 4"':i===4?' stroke-dasharray="3 4"':i===3?' stroke-dasharray="2 6"':'';
    graph+='<polyline fill="none" stroke="'+colors[i]+'" stroke-width="2.5"'+dash+' points="'+data.mem[id].map(p=>x(p[0])+','+y(p[1])).join(' ')+'"/>';
  }
  for(const [i,p] of point.entries())
    graph+='<circle cx="'+x(n)+'" cy="'+y(p[1])+'" r="'+(8-i)+'" stroke="white" fill="'+colors[i]+'"/>';
  $('curve').innerHTML=graph;
}
$('jumps').onclick=e=>{
  if(e.target.tagName==='BUTTON'){
    $('where').value=data.mem.m17.findIndex(x=>x[0]===+e.target.value);
    memory();
  }
};
$('load').onclick=e=>{if(e.target.tagName==='BUTTON'){workers=+e.target.value;update()}};
$('trace').onchange=$('baseline').onchange=$('focus').onchange=update;
$('threshold').onclick=e=>{if(e.target.tagName==='BUTTON'){cut=+e.target.value;update()}};
$('metric').onchange=$('unit').onchange=update;
$('where').oninput=memory;
$('minus').onclick=()=>{$('where').stepDown();memory()};
$('plus').onclick=()=>{$('where').stepUp();memory()};
$('reset').onclick=()=>{workers=7;cut=100;$('trace').value='0';$('baseline').value='2';$('focus').value='5';$('metric').value='put_q9900_ns';$('unit').value='1000';$('where').value=19;update();memory()};
update();memory();
</script>
</html>
'''

def render():
    rows=[]
    for i in (1,2):
        d=json.loads((HERE/f'run{i}.json').read_bytes())
        if len(d['summary']['rows'])!=36: raise ValueError('incomplete sweep')
        rows.append(d['summary']['rows'])
        if i==1: memory=d['config']['memory']
        elif d['config']['memory']!=memory: raise ValueError('memory checkpoints disagree')
    if any(len(v)!=44 for v in memory.values()): raise ValueError('memory checkpoints')
    return TEMPLATE.replace('__DATA__',json.dumps(dict(runs=rows,mem=memory),separators=(',',':'),allow_nan=False))

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true")
    if cli.parse_args().check:
        if PAGE.read_text()!=render(): raise ValueError("explorer differs from data")
        print("Performance viewer reproduces 72 summaries and 264 memory measurements")
    else:
        PAGE.write_text(render())
