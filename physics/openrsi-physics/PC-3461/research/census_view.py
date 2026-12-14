"""Offline SVG atlas. Run after census.py using Python 3."""
import csv
import gzip
import json
from pathlib import Path
import sys

def build(path):
    with (path/'census_levels.csv').open() as f:
        levels=sorted({float(z['K']) for z in csv.DictReader(f)})
    data=[[[] for _ in range(6)] for _ in levels]
    with gzip.open(path/'census_roots.csv.gz','rt') as f:
        for z in csv.DictReader(f):
            if z['accepted']=='1':
                data[levels.index(float(z['K']))][int(z['n'])].append(
                    [round(float(z['g']),10),round(float(z['p']),10),int(z['initial_sign'])])
    page=HTML.replace('%%K%%',json.dumps(levels)).replace('%%DATA%%',json.dumps(data,separators=(',',':')))
    (path/'census.html').write_text(page,encoding='utf-8')

HTML='''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>PC-3461 · Numerical shooting atlas</title>
<style>
*{box-sizing:border-box}body{margin:auto;padding:2rem;max-width:1250px;background:#fafaf8;color:#142f40;font:16px/1.5 system-ui,sans-serif}
h1{font:normal 2.1rem Georgia,serif;margin:0}p{margin:.5rem 0 1.2rem}main{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,325px),1fr));gap:14px}
section{padding:12px;background:white;border:1px solid #d8e0e3;border-radius:8px}h2{margin:0 6px;font-size:1rem}
small{float:right;color:#526575;font-weight:normal}svg{display:block;width:100%;font:12px system-ui}
circle{cursor:crosshair}circle:hover{stroke:#132831;stroke-width:3px}aside{display:flex;gap:18px;align-items:center;flex-wrap:wrap;margin-bottom:1rem}
input[type=range]{flex:1 0 160px;accent-color:#126455}select{background:white;color:inherit;border:1px solid #aebdc3;padding:8px;font-size:1rem}
footer{font-size:.88rem;color:#526575;margin-top:1rem}.pos{color:#006c8c}.neg{color:#aa420b}
</style><h1>Regular horizon candidates</h1>
<p>Negative Λ · Ordered axes · Each dot is one numerical match at the selected angular constant.</p>
<aside><label>K <select id="level"></select></label>
<input type="range" aria-label="Angular level index" id="bar" min="0" step="1">
<label><input type="checkbox" id="zoom"> Fit each panel</label>
<b class="pos">● Positive</b><b class="neg">● Negative</b></aside>
<main id="grid"></main>
<footer>The axes show the first-axis values g = G(0) and p = P(0). Color gives the sign of G‴(0). Hover for coordinates.
The slider steps through a nonuniform set of levels. Empty panels and gaps show what the finite search found.
They do not rule out other solutions. All values use Λ = −1, c = 1 and inward Q′(0) = 1.</footer>
<script>
const levels=%%K%%, data=%%DATA%%;
const pick=document.getElementById("level"),bar=document.getElementById("bar"),grid=document.getElementById("grid"),zoom=document.getElementById("zoom");
levels.forEach((k,i)=>pick.add(new Option(k.toPrecision(10).replace(/0+$/,''),i)));
bar.max=levels.length-1;
function panel(d,n,range){
let [a,b,c,e]=range;
if(zoom.checked && d.length){
const xs=d.map(z=>z[0]),ys=d.map(z=>z[1]);a=Math.min(...xs);b=Math.max(...xs);c=Math.min(...ys);e=Math.max(...ys);
const xpad=Math.max(.06*(b-a),1e-6),ypad=Math.max(.08*(e-c),1e-6);a=Math.max(0,a-xpad);b+=xpad;c=Math.max(0,c-ypad);e+=ypad;
}
const X=x=>56+277*(x-a)/(b-a),Y=y=>211-181*(y-c)/(e-c);
const fmt=(z,span)=>Number(z.toFixed(Math.min(8,Math.max(2,Math.ceil(-Math.log10(span))+2))));
let s='<section><h2><small>'+d.length+' samples</small>Order '+n+'</h2><svg viewBox="0 0 360 250" role="img" aria-label="Order '+n+' scatter plot">';
s+='<g fill="#465960" text-anchor="middle">';
for(let i=0;i<=4;i++){
const x=a+(b-a)*i/4,y=c+(e-c)*i/4;
s+='<path d="M'+X(x)+' 30V211 M56 '+Y(y)+'H333" stroke="#e0e6e7"/><text x="'+X(x)+'" y="228">'+fmt(x,b-a)+'</text><text x="51" y="'+(Y(y)+4)+'" text-anchor="end">'+fmt(y,e-c)+'</text>';
}
s+='<text x="55" y="15">p</text><text x="195" y="245">g</text></g>';
for(const [g,p,sign] of d){
s+='<circle cx="'+X(g)+'" cy="'+Y(p)+'" r="2.15" fill="'+(sign>0?'#006c8c':'#ae470e')+'"><title>g = '+g+' · p = '+p+' · '+(sign>0?'positive':'negative')+'</title></circle>';
}
if(!d.length)s+='<text x="195" y="125" text-anchor="middle" fill="#425466">No matches sampled</text>';
return s+'</svg></section>';
}
function show(i){
pick.value=bar.value=i;
const sets=data[i], all=sets.flat();
let range=[0,Math.max(.4,Math.ceil(10*Math.max(0,...all.map(z=>z[0])))/10),0,Math.max(.6,Math.ceil(10*Math.max(0,...all.map(z=>z[1])))/10)];
grid.innerHTML=sets.map((d,n)=>panel(d,n,range)).join('');
}
pick.onchange=()=>show(+pick.value);bar.oninput=()=>show(+bar.value);zoom.onchange=()=>show(+bar.value);
show(levels.indexOf(.02));
</script></html>'''
if __name__=='__main__':
    build(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)
