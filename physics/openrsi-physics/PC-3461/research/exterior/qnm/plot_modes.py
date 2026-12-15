"""Plot selected resonances. The two imaginary axes have different scales."""
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

here=Path(__file__).resolve().parent
def rows(name):
    with (here/name).open() as f:
        return [r for r in csv.DictReader(f) if float(r['tau'])==.1]

g=rows('growing.csv')
d=rows('damped.csv')
ink,slate,hot,cold='#14293b','#41586a','#b74220','#007781'
plt.rcParams.update({'font.size':11,'axes.labelcolor':ink,'text.color':ink,
                     'xtick.color':slate,'ytick.color':slate,'axes.axisbelow':True})
fig,(a,b)=plt.subplots(1,2,figsize=(11.4,4.8))
fig.subplots_adjust(.08,.205,.975,.75,.29)
fig.text(.026,.914,'Selected global gravitational frequencies',weight='bold',fontsize=18)
fig.text(.026,.839,r'Non-Kerr exterior   •   $\tau=+0.10$   •   Fixed conformal metric and ingoing extremal horizon',color=slate,fontsize=11.5)
for ax,title,color in [(a,'Growing rotating modes',hot),(b,'Damped biaxial modes',cold)]:
    for s in ax.spines.values(): s.set_visible(False)
    ax.set_facecolor('#f4f7f9')
    ax.grid(color='white',lw=1.4)
    ax.axhline(0,color='#798b96',lw=1)
    ax.tick_params(length=0,pad=6)
    ax.set_title(title,loc='left',fontsize=12.5,color=color,weight='bold',pad=9)
    ax.set_xlabel(r'Re $\omega$',labelpad=6)
    ax.set_ylabel(r'Im $\omega$',labelpad=6)
a.set(xlim=(3.6,18.6),ylim=(0,.0215),xticks=range(4,19,2),yticks=np.arange(0,.021,.005))
for r in g:
    x,y=float(r['re']),float(r['im'])
    a.scatter(x,y,marker='o',s=64,color=hot,lw=1.1,edgecolor='white')
    label=r'$m_\psi=8$' if int(r['m_psi'])==8 else r['m_psi']
    a.annotate(label,(x,y),xytext=(0,8),textcoords='offset points',ha='center',color=hot,fontsize=10)
b.set(xlim=(1.25,12.6),ylim=(-6.35,0),xticks=range(2,13,2),yticks=range(-6,1))
for v,m,label,col in [(0,'o','even',cold),(1,'^','odd',ink)]:
    p=[(float(r['re']),float(r['im'])) for r in d if int(r['seed_j'])%2==v]
    b.scatter(*zip(*p),s=60,marker=m,color=col,lw=.8,edgecolor='white',label=label)
b.legend(loc='lower left',frameon=True,facecolor='white',edgecolor='none',ncol=2,fontsize=10,handletextpad=.2,columnspacing=1)
b.annotate('two modes',(5.3,-3.69),(2.0,-2.85),color=slate,fontsize=9,
           arrowprops={'arrowstyle':'-','color':slate,'shrinkB':7})
fig.text(.026,.033,r'Each point represents one frequency. Labels at left give $m_\psi$. Both panels use $m_\phi=0$ and different vertical scales.',fontsize=10,color=slate)
fig.savefig(here/'spectrum.png',dpi=165)
