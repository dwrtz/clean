"""Build the standalone M15 explorer from the two summaries and individual scan timings."""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PAGE=HERE/"Performance.html"
TEMPLATE=r'''<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>CLean M15 · Epoch reclamation</title>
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
.m14{--fill:#728591}.scalar{--fill:#c87a36}.guard{--fill:#007a6b}.defer{--fill:#8464bb}
.dim{color:var(--dim)}
.group{display:grid;grid-template-columns:118px 1fr;gap:8px;padding:15px 6px;margin:4px 0;border:1px solid transparent;width:100%;border-top-color:#e3ebe6;background:white;text-align:left;align-items:center}
.group.selected,.group:hover{background:#eff9f4;border-color:#75ad9f;color:var(--ink)}
.group small{display:block;font-size:11px;font-weight:450}
.bar{display:grid;grid-template-columns:28px 1fr 66px;align-items:center;gap:5px;font:12px/1.9 var(--mono);text-align:right}
.bar em{font:11px system-ui,sans-serif;color:var(--dim)}
.bar.guard{font-weight:bold;color:#006855}
.track{height:12px;background:#e8eeeb;border-radius:2px;overflow:hidden}
.track i{display:block;height:100%;background:var(--fill);border-radius:2px}
.bar.second i{opacity:.68}
.side{display:grid;grid-template-columns:1.65fr 1fr 1fr;gap:7px 4px;align-items:center;font-size:12px;color:#d6ece5}
.side b{text-align:right;font:600 12px var(--mono);color:white;white-space:nowrap}
.side .tag{text-align:right;font-size:10px}
.note{font-size:13px;margin-top:12px;line-height:1.5}
#plots{margin:13px 0}
#live{margin-top:14px}
#samples{margin-top:18px}
#samples .tag{font-size:11px}
.chart{display:grid;grid-template-columns:28px 1fr;gap:4px;margin:16px 0 0}
.chart svg{display:block;width:100%;height:105px}
.axis{display:flex;justify-content:space-between;font:11px var(--mono);color:var(--dim)}
.y{flex-direction:column;align-items:end;line-height:1}
.method{margin-top:14px}
footer{margin:16px 4px}
summary{cursor:pointer;font-weight:650;color:var(--green)}
footer p{margin:7px 0}
[hidden]{display:none!important}
@media(max-width:900px){.layout{grid-template-columns:1fr}.side{font-size:14px}.side b{font-size:14px}.scores{max-width:410px}.filters{justify-content:start;gap:14px 20px}}
@media(max-width:610px){main{padding:17px 11px}.block{padding:14px}.panes{grid-template-columns:1fr}.choices button{padding:8px 10px}.bar{font-size:12px;grid-template-columns:28px 1fr 57px}.side,.side b{font-size:12px}.group{grid-template-columns:1fr;padding:9px 4px}.group small{display:inline;margin-left:9px}.tag{font-size:10px}.filters{margin:13px 0}.strap{gap:4px}#reset{padding:6px 10px}.chart svg{height:85px}}
</style>
<main>
<div class="strap"><span class="tag">CLean &nbsp; / &nbsp; M15 &nbsp; / &nbsp; Performance</span><button id="reset">Reset</button></div>
<h1>What does live collection cost?</h1>
<p class="muted" id="intro"></p>
<div class="block filters flex">
<div><label id="wl">Workload</label><div role="group" aria-labelledby="wl" class="choices" id="work"><button value="growth">Live growth</button><button value="warm">Warm map</button></div></div>
<div><label id="rl">Readers</label><div role="group" aria-labelledby="rl" class="choices" id="readers"><button value="1">1</button><button value="4">4</button><button value="7">7</button></div></div>
<div><label for="metric">Compare</label><select id="metric">
<option value="read_mps">Read throughput</option><option value="write_mps">Insert throughput</option>
<option value="peak">Peak memory</option><option value="mid">Before final collection</option>
<option value="read_q990_ns">Read p99</option><option value="put_q990_ns">Insert p99</option>
<option value="put_q999_ns">Insert p99.9</option><option value="worst">Slowest insert</option></select></div>
<div><label for="focus">Inspect</label><select id="focus">
<option value="m14">M14</option><option value="scalar">M15 per call</option>
<option value="guard" selected>M15 per 64</option><option value="defer">M15 deferred</option></select></div>
</div>
<div class="layout">
<section class="block">
<h2 id="title"></h2><small id="caption"></small>
<div id="plots"></div>
<small>Choose a row to inspect. A and B show two runs on one shared host.</small>
</section>
<aside class="block dark" id="detail" aria-live="polite"></aside>
</div>
<section class="block" id="live">
<div class="flex"><div><h2 id="freed"></h2><small>Each step counts retired tables freed by a completed sweep.</small></div>
<div class="choices"><label for="round" style="margin:0">Trial</label><select id="round" aria-label="Throughput trial"></select></div></div>
<div id="samples" class="panes" aria-live="polite"></div>
<p class="note muted" id="tip"></p>
</section>
<section class="block method"><div class="tag">Reading the tradeoff</div><p class="note" id="takeaway"></p></section>
<footer><details><summary>Methods and limitations</summary>
<p>Each provider uses 16 shards. Readers repeat an independently generated stream of 65,536 lookups, with about 5% misses. Each response and the final map are checked. Lookups use keys from the original population and a disjoint miss stream. They do not target newly inserted keys.</p>
<p>In the growth experiment the writer inserts 184,320 distinct keys. A separate collector polls progress notifications every 1,024 inserts. It can coalesce them if it falls behind. M14 and M15 deferred perform no online sweeps. During the warm test each reader performs 262,144 lookups on 49,152 existing entries without a writer or sweep.</p>
<p>Each result uses eight measured rounds for growth and six for a warm map. The throughput ratios compare providers within each round, then take the median. This can differ from the ratio of the displayed medians. Numbers above 100% mean a higher rate than the comparison provider. Read throughput spans first worker start to last reader finish. Insert throughput uses the writer’s own interval.</p>
<p>Latency distributions pool a separate instrumented pass. The first lookup in each guarded group pays for guard acquisition and the last for release. Exact bins extend through 4,095 ns. Larger samples use power-of-two bins with the upper edge shown. The slowest insert is an exact maximum from these timed passes, including any scheduling delays. Peak memory counts requested bytes including the private table under construction. It excludes allocator overhead and harness storage.</p>
<p>These synchronous calls have no external queue or arrival schedule. All measured trials are included. The two runs used one shared AMD EPYC 9V74 host. One warm seven-reader M14 throughput trial lacked a common interval across all workers. All growth trials had one. Guard lifetimes here are short. A paused reader could retain many tables for much longer.</p>
</details></footer>
</main>
<script>
const data=__DATA__, $=id=>document.getElementById(id);
const names={m14:'M14',scalar:'M15 per call',guard:'M15 per 64',defer:'M15 deferred'};
const sub={m14:'No guards',scalar:'Pin each read',guard:'Pin 64 reads',defer:'Pin 64, defer frees'};
const fmt=x=>x.toLocaleString('en-US'), pct=x=>(x*100).toFixed(1)+'%', mb=x=>(x/1e6).toFixed(2);
const ms=x=>(x/1e6).toFixed(2);
let kind='growth', workers=7;
for(let i=0;i<8;i++)$('round').add(new Option(String(i+1),String(i)));
function plotEvents(trial,j) {
 const {len,ev,scans,after,peak}=trial;
 let total=0,path='M0 100';
 for (const [t,k] of ev) {
   total+=k;
   path+=' H'+(t/len*500)+' V'+(100-total/64*100);
 }
 const caption=total+' of 64 freed by '+scans+' completed sweeps in '+ms(len)+' ms';
 const grid=[0,25,50,75,100].map(y=>'<path d="M0 '+y+'H500" stroke="#d5dfdb" vector-effect="non-scaling-stroke"/>').join('');
 const line=path+' H500';
 return '<div><div class="flex"><span class="tag">Run '+(j?'B':'A')+' · '+total+' of 64 freed</span><small>'+mb(peak)+' MB peak</small></div>'+
 '<div class="chart"><div class="axis y"><span>64</span><span>32</span><span>0</span></div><svg viewBox="0 -3 500 106" role="img" aria-label="'+caption+'" preserveAspectRatio="none">'+grid+
 '<path d="'+line+' V100 H0 Z" fill="#008669" fill-opacity=".10"/><path d="'+line+'" stroke="#007a6b" stroke-width="2" fill="none" vector-effect="non-scaling-stroke"/></svg>'+
 '<span></span><div class="axis"><span>0 ms</span><span>'+ms(len/2)+'</span><span>'+ms(len)+' ms</span></div></div>'+
 '<p class="note muted">'+scans+' completed sweeps during inserts · '+after+' tables left for final collection</p></div>';
}
function update(){
 const grow=kind==='growth', metric=$('metric'), focus=$('focus');
 for(const b of $('work').children)b.setAttribute('aria-pressed',b.value===kind);
 for(const b of $('readers').children)b.setAttribute('aria-pressed',+b.value===workers);
 for(const b of metric.options)b.disabled=!grow&&['write_mps','put_q990_ns','put_q999_ns','worst'].includes(b.value);
 focus.options[3].disabled=!grow;
 if(metric.selectedOptions[0].disabled)metric.value='read_mps';
 if(focus.selectedOptions[0].disabled)focus.value='guard';
 const k=metric.value,m=focus.value,rate=k.endsWith('mps'),memory=['mid','peak'].includes(k);
 const unit=rate?'million ops/s':memory?'MB requested':k==='worst'?'ms':'ns';
 const display=v=>rate?v.toFixed(2):memory?mb(v):k==='worst'?ms(v):fmt(v);
 const rows=data.map(x=>x.filter(r=>r.kind===kind&&r.readers===workers));
 const pair=rows.map(x=>x.find(r=>r.provider===m));
 const max=Math.max(...rows.flat().map(x=>x[k]));
 $('intro').textContent=grow?'One writer grows a 16-shard map from 12,288 to 196,608 keys while readers keep looking up values.':'A prefilled 49,152-key map isolates reader overhead. No writer or collector runs during the test.';
 $('title').textContent=metric.selectedOptions[0].text+' · '+unit;
 $('caption').textContent=(rate?'Higher is faster.':memory?'Lower uses less memory.':'Lower is faster.')+' All bars start at zero.'+(k==='put_q999_ns'?' Values above 4,095 ns show bin upper bounds.':'');
 $('plots').innerHTML=rows[0].map((r,i)=>{
   const code=r.provider;
   const values=rows.map(a=>a[i][k]);
   return '<button class="group '+(code===m?'selected':'')+'" aria-pressed="'+(code===m)+'" value="'+code+'"><span>'+names[code]+'<small>'+sub[code]+'</small></span><span>'+values.map((v,j)=>'<span class="bar '+code+(j?' second':'')+'"><em>'+(j?'B':'A')+'</em><span class="track"><i style="width:'+(v*100/max)+'%"></i></span>'+display(v)+'</span>').join('')+'</span></button>';
 }).join('');
 const line=(label,f)=>'<span>'+label+'</span>'+pair.map((r,i)=>'<b>'+f(r,i)+'</b>').join('');
 $('detail').innerHTML='<div class="tag">'+workers+' reader'+(workers===1?'':'s')+' · '+(grow?'Growth':'Warm')+'</div><h2 style="margin-top:8px">'+names[m]+' · throughput</h2><div class="scores">'+pair.map((r,i)=>'<div><small>Run '+(i?'B':'A')+'</small><div class="score">'+pct(r.read_vs_m14)+'</div></div>').join('')+'</div><small>Share of M14 throughput, paired within rounds</small><hr><div class="side"><span></span><span class="tag">Run A</span><span class="tag">Run B</span>'+
 line('Reads, M/s',x=>x.read_mps.toFixed(2))+line('Read p99, ns',x=>fmt(x.read_q990_ns))+
 (grow?line('Inserts, M/s',x=>x.write_mps.toFixed(2))+line('Insert p99, ns',x=>fmt(x.put_q990_ns))+line('Peak, MB',x=>mb(x.peak))+line('After growth, MB',x=>mb(x.mid))+line('After sweep, MB',x=>mb(x.final)):line('Map, MB',x=>mb(x.peak))+line('Median read, ns',x=>fmt(x.read_q500_ns)))+
 '</div><hr><div class="side"><span class="tag" style="text-align:left">Read rate</span><span class="tag">Run A</span><span class="tag">Run B</span>'+
 (grow?line('vs deferred',x=>pct(x.read_vs_defer)):line('per reader, M/s',x=>(x.read_mps/workers).toFixed(2)))+'</div><p class="note">Rates use medians of '+pair[0].rounds+' trials. The p99 values use a separate pass.</p>';
 $('live').hidden=!grow;
 if (grow) {
   $('freed').textContent=names[m]+' · tables freed while inserting';
   $('samples').innerHTML=pair.map((r,i)=>plotEvents(r.trials[+$('round').value],i)).join('');
   $('tip').textContent=(m==='m14'||m==='defer')?'This configuration retains every retired table until the workers finish. Select M15 per call or M15 per 64 to inspect live reclamation.':'These are individual throughput trials. Each time axis spans that trial’s writer interval. The steps show when sweeps returned, which can be later than the individual frees.';
 }
 $('takeaway').textContent=!grow?'Pinning once for 64 reads spreads the atomic acquisition and release across the group. Each lookup can observe a different point in time.':k.startsWith('put')||k==='worst'||k==='write_mps'?'Only 64 of 184,320 inserts resize a table. Compare p99 with p99.9 and the slowest insert. Long delays can include descheduling on this shared host.':memory?'The peak includes a privately built table during growth. The final sweep frees any old tables left after workers finish. The M15 map still carries guard storage after that sweep.':'Compare M15 per call with M15 per 64 to see the benefit of reusing a guard. Compare M15 per 64 with M15 deferred to isolate the impact of scanning and freeing tables under load.';
}
$('work').onclick=e=>{if(e.target.tagName==='BUTTON'){kind=e.target.value;update()}};
$('readers').onclick=e=>{if(e.target.tagName==='BUTTON'){workers=+e.target.value;update()}};
$('plots').onclick=e=>{const b=e.target.closest('button');if(b){const i=[...$('plots').children].indexOf(b);$('focus').value=b.value;update();$('plots').children[i].focus({preventScroll:true})}};
$('focus').onchange=$('metric').onchange=$('round').onchange=update;
$('reset').onclick=()=>{kind='growth';workers=7;$('focus').value='guard';$('metric').value='read_mps';$('round').value=0;update()};
update();
</script>
</html>
'''

def render():
    data=[]
    for i in (1,2):
        run=json.loads((HERE/f'run{i}.json').read_bytes())
        rows=run["summary"]["rows"]
        if len(rows)!=21:
            raise ValueError("M15 summary incomplete")
        data.append(rows)
        for row in rows:
            if row["kind"]=="warm":
                continue
            idx=["growth",row["readers"],row["provider"]]
            measurements=[r for r in run["raw"] if r[0][2:]==idx and r[0][1]>=0]
            row["worst"]=max(r[-1][0] for r in measurements if r[0][0]=="latency")
            trials=row["trials"]=[]
            for case,values,streams,scans,*_ in measurements:
                if case[0]!="throughput":
                    continue
                a,b=values[:2]
                observed=[(e-a,k) for _,_,e,k in scans if e<=b]
                trials.append(dict(len=b-a,ev=[(t,k) for t,k in observed if k],
                                   scans=len(observed),after=values[9],peak=values[4]))
                if case[1]!=len(trials)-1:
                    raise ValueError("trial index")
            if len(trials)!=8:
                raise ValueError("M15 sweep data incomplete")
    return TEMPLATE.replace("__DATA__",json.dumps(data,separators=(",",":"),allow_nan=False))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check",action="store_true")
    if p.parse_args().check:
        if PAGE.read_text()!=render():
            raise ValueError("performance view differs from archives")
        print("Performance viewer reproduces 42 summaries and 192 growth traces")
    else:
        PAGE.write_text(render())
