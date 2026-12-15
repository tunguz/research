"""Draw boundary data and the short-time tensor response from saved values."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path
here=Path(__file__).resolve().parent
ink='#193247'
plt.rcParams.update({'font.size':11,'text.color':ink,'axes.labelcolor':ink,
                     'xtick.color':ink,'ytick.color':ink,'axes.edgecolor':'#77909C'})
fig=plt.figure(figsize=(11.7,5.6))
fig.text(.055,.91,"Boundary rotation and a local gravitational pulse",fontsize=19,weight='bold')
fig.text(.055,.85,"Rotating vacuum exterior   /   symmetric branch, n = 1   /   numerical solutions",color='#486476')
ax=fig.add_axes([.09,.225,.35,.49])
bx=fig.add_axes([.55,.225,.354,.49])
for k,color in zip(['10','25','50'],['#7E6CA8','#0A776C','#AF4A27']):
    data=np.genfromtxt(here/('fine'+k+'_source.csv'),delimiter=',',names=True)
    ax.plot(data['U'],data['q'],label=r'$\tau=$'+str(int(k)/100),lw=2,color=color)
ax.axhline(0,color='#A2AEB7',lw=.8,zorder=-1)
ax.set(xlim=(-1,1),ylabel='Rotation  q',xlabel='Invariant latitude  U')
ax.grid(color='#E5EAED',zorder=-2,lw=.5)
ax.spines[['top','right']].set_visible(False)
ax.legend(ncol=3,loc='upper center',frameon=False,fontsize=9,columnspacing=1,handlelength=1.2)
ax.set_title('Inferred boundary rotation',loc='left',weight='bold',pad=13,fontsize=12)
data=np.load(here/'fine25_pulse.npz')
U=data['du']
X=data['mu']
g=data['delta_phi']*1e4
p=bx.pcolormesh(U,X,g.T,cmap='RdBu_r',shading='auto',vmin=-3.6,vmax=3.6,rasterized=True)
bx.set(xlim=(-.26,.26),ylim=(.55,.85),ylabel=r'Orbit coordinate  $\mu$',xlabel=r'Logarithmic radial offset  $u-u_0$')
bx.set_title(r'Fixed-source pulse   /   $\tau=0.25$,  $t=0.016$',loc='left',weight='bold',pad=13,fontsize=12)
cb=fig.colorbar(p,cax=fig.add_axes([.92,.225,.012,.49]))
cb.ax.set_title(r'$10^4\delta S$',fontsize=10, pad=8)
fig.text(.055,.055,"The right panel measures the change in the second circle’s squared length at fixed values of the other two angular metric entries.",fontsize=10,color='#486476')
fig.savefig(here/'exterior.png',dpi=145)
