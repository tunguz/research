"""Compare the global growth rates with the matched-spin controls."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from verify import HERE, load
import numpy as np

t=load('branch_fine')
w=sorted((r for r in load('matched') if r['n']==21 and r['tau']),key=lambda r:r['tau'])
x=[r['tau'] for r in t]
y=[1.e3*r['sigma'] for r in t]
ink,light,hot,cold='#162e40','#456174','#b94623','#007777'
plt.rcParams.update({'font.size':11,'text.color':ink,'axes.labelcolor':ink,
                     'xtick.color':light,'ytick.color':light,'axes.axisbelow':True})
fig,(a,b)=plt.subplots(1,2,figsize=(11.7,4.9),gridspec_kw={'width_ratios':[1.6,1]})
fig.subplots_adjust(left=.075,right=.98,bottom=.21,top=.745,wspace=.34)
fig.text(.035,.916,'One growing biaxial mode continues through Kerr',weight='bold',fontsize=17)
fig.text(.035,.842,r'Global metric perturbations   •   $m_\psi=m_\phi=0$   •   Ingoing horizon and fixed conformal boundary',fontsize=11,color=light)
for ax in [a,b]:
    ax.set_facecolor('#f3f6f7')
    for s in ax.spines.values(): s.set_visible(False)
    ax.tick_params(length=0,pad=5)
    ax.grid(color='white',lw=1.5)
for ax,title in [(a,'Growth per unit boundary time'),(b,'Change from Kerr at equal spins')]:
    ax.set_title(title,loc='left',weight='bold',fontsize=12,pad=10)
a.plot(x,y,color=cold,marker='o',ms=6,mec='white',lw=1.8,label='Branch samples')
a.scatter([r['tau'] for r in w],[1000*r['kerr'] for r in w],marker='D',s=55,
          edgecolors='white',color=ink,label='Matched Kerr',zorder=4)
a.annotate('Kerr seed',(0.,y[3]),(.022,2.932),arrowprops={'arrowstyle':'-', 'color':ink,'shrinkB':6},fontsize=10)
a.set(ylim=(2.42,3.01),xlim=(-.125,.275),xticks=[-.1,0,.1,.2,.25])
a.set_xlabel(r'Deformation $\tau$',labelpad=5)
a.set_ylabel(r'Growth rate $10^3\sigma$',labelpad=5)
a.legend(loc='lower left',fontsize=10,facecolor='white',framealpha=.9,edgecolor='none')
b.set(xlim=(-16.,9),ylim=(2.65,-.65),xticks=[-15,-10,-5,0,5])
b.set_yticks([0,1,2],[r'$\tau=-0.10$',r'$\tau=+0.10$',r'$\tau=+0.25$'])
b.axvline(0,color=light,lw=1.1)
for i,r in enumerate(w):
    pct=100*(r['ratio']-1)
    color=hot if pct>0 else cold
    b.barh(i,pct,height=.45,color=color)
    b.text(pct/2,i,('%+.1f%%'%pct).replace('-','−'),color='white',weight='bold',
           ha='center',va='center',fontsize=9.7)
b.set_xlabel('Relative change (%)',labelpad=5)
fig.text(.034,.034,'All growth rates are positive. Each exterior has its own fixed boundary metric. The line connects numerical samples.',fontsize=10,color=light)
fig.savefig(HERE/'trajectory.png',dpi=145)
