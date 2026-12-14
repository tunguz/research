"""Render a static figure from the numerical order-one scan."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

HERE = Path(__file__).resolve().parent
with (HERE/'fourier_curves.csv').open() as f:
    rows = [r for r in csv.DictReader(f) if r['n']=='1']
with (HERE/'fourier_controls.csv').open() as f:
    controls = {r['profile']:r for r in csv.DictReader(f) if r['degree']=='32'}

ink = '#14293e'
colors = ['#11619b', '#178169', '#aa4319']
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':ink,
                     'xtick.color':ink,'ytick.color':ink,'axes.labelcolor':ink})
fig,ax = plt.subplots(figsize=(11,6.25))
fig.subplots_adjust(left=.115, bottom=.201, top=.793, right=.853)
fig.text(.035,.93,'Order one  /  Different gravitational modes cross the bound',fontsize=17,
         weight='bold')
fig.text(.035,.873,'Lowest angular eigenvalue in each Fourier sector on the equal-spin slice. '
         'All three sectors have $k^I m_I = 0$.',fontsize=11.5)
ax.set_xlim(-8,12)
ax.set_ylim(-.271,-.226)
ax.set_xticks(range(-8,13,2))
ax.set_yticks([-.27,-.26,-.25,-.24,-.23])
ax.yaxis.set_major_formatter(FuncFormatter(lambda y,pos: f'{y:.2f}'.replace('-','−')))
ax.tick_params(axis='both',pad=8,length=0)
ax.set_ylabel(r'Lowest $\lambda$ in sector',labelpad=9)
ax.set_xlabel(r'Branch amplitude $\tau$  •  Kerr seed at zero',labelpad=8)
ax.axhspan(-.271,-.25,color='#fcf2e9',zorder=0)
ax.axvline(0,ls=':',lw=1.2,color='#748699')
ax.grid(axis='y',lw=.7,color='#d3dce0',zorder=0)
ax.axhline(-.25,color='#754522',lw=1.4)
ax.text(12.35,-.25,'BF bound',color='#754522',va='center')
for s in ax.spines.values():
    s.set_visible(False)
for a,color in enumerate(colors):
    data = [r for r in rows if int(r['a'])==a]
    x,y = (list(map(float,[r[k] for r in data])) for k in ('tau','lambda1'))
    assert len(x)==41 and x==sorted(x)
    ax.plot(x,y,color=color,lw=2.4)
    label = ['(0, 0)','(1, −1)','(2, −2)'][a]
    ax.text(12.35,y[-1]-(.00068 if a==1 else 0),label,color=color,va='center',weight='bold')
    if a==0:
        m = [float(r['kerr1']) for r in data]
        ax.plot(x,m,color=ink,lw=1.65,ls=(0,(4,2.5)))
        ax.text(12.35,m[-1],'Matched Kerr',va='center',fontsize=10.5)
for a,left,right,dy in [
        (0,'n1_-5.63182_N64','n1_-5.63180_N64',-20),
        (2,'n1_3.61866_N80','n1_3.61868_N80',-20),
        (1,'n1_10.4288_N80','n1_10.4289_N80',-20)]:
    l,r=controls[left],controls[right]
    x,y=float(l['tau']),float(r['tau'])
    f,g=float(l['lambda1'])+.25,float(r['lambda1'])+.25
    assert f*g<0
    t=x-f*(y-x)/(g-f)
    ax.plot(t,-.25,'o',ms=7,mec='white',mew=1.1,color=colors[a],zorder=5)
    ax.annotate(f'{t:.3f}'.replace('-','−'),(t,-.25),xytext=(-15,dy),
                textcoords='offset points',ha='center',weight='bold',fontsize=10,
                bbox=dict(fc='#fcf2e9',ec='none',pad=1),color=colors[a])
fig.text(.035,.035,'Straight lines join 41 numerical samples per sector. Crossing labels use refined brackets. '
         'The dashed line uses the same two spins.',fontsize=9.3,color='#4b5c6b')
fig.savefig(HERE/'order_one.png',dpi=155)
