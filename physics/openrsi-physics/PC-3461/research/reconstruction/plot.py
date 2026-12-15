"""Static comparison of a gauge-invariant Weyl component at T=0, r=1."""
import csv
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from data import HERE, eigenmode, packet, angular_fields, initial


def main():
    ink = '#14293e'
    cmap = LinearSegmentedColormap.from_list('Weyl',['#174771','#468ab5','#a0cde3',
                                              '#faf8f1','#f3c18c','#ce6643','#862e34'])
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'text.color':ink,
                         'xtick.color':ink,'ytick.color':ink,'axes.labelcolor':ink})
    fig,axes = plt.subplots(1,2,figsize=(10.4,5.6))
    fig.subplots_adjust(left=.088,right=.96,wspace=.14,top=.718,bottom=.245)
    fig.text(.045,.92,'Radiative curvature of the two non-Kerr perturbations',fontsize=17,weight='bold')
    fig.text(.045,.851,'The first mode is constant around each circle. The second changes sign four times around the relative angle.',
             fontsize=10.6)
    xedge = np.linspace(-1,1,41)
    cedge = np.linspace(0,2*np.pi,49)
    x = .5*(xedge[1:]+xedge[:-1])
    chi = .5*(cedge[1:]+cedge[:-1])
    rows = []
    for tau,ax,title in zip((-6,4),axes,
                [r'$\tau=-6$   ·   invariant mode $(0,0)$',r'$\tau=4$   ·   Fourier pair $\pm(2,-2)$']):
        bg,a,p,lam,_ = eigenmode(tau)
        ell = bg['G'](1.)*np.sqrt(bg['P'](1.))/bg['B'](1.)
        assert abs(p*ell+a)<1e-12
        rr=packet(0.,lam)[-1]
        Y=np.array([angular_fields(tau,t)[0][2,2] for t in x])
        field=-.5*rr*(Y[:,None]*np.exp(-1j*a*chi)).real
        for i in (1,18,36):
            j=9
            assert abs(field[i,j]-initial(tau,x[i],0.,ell*chi[j])[-1][2,2])<1.e-12
        peak=np.max(abs(field))
        rows.extend((tau,t,c,field[i,j],field[i,j]/peak) for i,t in enumerate(x) for j,c in enumerate(chi))
        im=ax.pcolormesh(cedge,xedge,field/peak,cmap=cmap,vmin=-1,vmax=1,shading='flat')
        ax.set_xticks(np.linspace(0,2*np.pi,5),['0','π/2','π','3π/2','2π'])
        ax.set_yticks([-1,-.5,0,.5,1])
        ax.set_title(title,loc='left',color=ink,pad=10,fontsize=12)
        ax.tick_params(length=0,pad=6)
        for spine in ax.spines.values():
            spine.set_visible(False)
    axes[0].set_ylabel('Orbit coordinate  $x$')
    axes[1].tick_params(labelleft=False)
    fig.text(.525,.15,r'Relative angle  $\theta_- - \theta_+$',ha='center',fontsize=11)
    cb=fig.colorbar(im,cax=fig.add_axes([.125,.062,.205,.025]),orientation='horizontal',ticks=[-1,0,1])
    cb.outline.set_visible(False)
    cb.ax.tick_params(length=0,pad=4)
    fig.text(.37,.067,'Signed Weyl component along the fibre at $T=0$, $r=1$.',fontsize=10)
    fig.text(.37,.026,'Each panel is scaled to its own peak magnitude. Amplitudes are arbitrary.',fontsize=9,color='#526476')
    with (HERE/'curvature.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['tau','x','relative_angle','weyl_44','per_panel_normalized'])
        writer.writerows(rows)
    fig.savefig(HERE/'curvature.png',dpi=140)


if __name__=='__main__':
    main()
