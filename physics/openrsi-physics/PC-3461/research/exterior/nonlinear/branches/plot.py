"""Plot the coarse continuation, with independently corrected intersections."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from continuation import Arc, encode, geometry
from hunt import DEPTH, load

HERE = Path(__file__).resolve().parent
BLUE, COPPER, INK = '#1c6096', '#b74d23', '#1b3343'


def run():
    with (HERE/'paths.csv').open() as f:
        records = list(csv.DictReader(f))
    plt.rcParams.update({'font.size':10, 'text.color':INK, 'axes.labelcolor':INK,
                         'xtick.color':INK, 'ytick.color':INK, 'axes.edgecolor':'#b8c2ca'})
    fig, axes = plt.subplots(2,2,figsize=(10,6.6),sharex='col',sharey='row')
    fig.subplots_adjust(left=.103,right=.975,bottom=.149,top=.826,hspace=.125,wspace=.112)
    fig.text(.04,.941,'Three outer solutions at one cut for each horizon',fontsize=17,weight='bold')
    fig.text(.04,.893,'Two solutions meet at a fold. The curvature jump is nonzero at every sampled point.',fontsize=11)
    for col, (tau,D) in enumerate(DEPTH.items()):
        p = Arc(tau).problem(D)
        anchor = [geometry(p, encode(p,r), True) for r in load(tau)]
        for i, key in enumerate(('b2','jump')):
            ax = axes[i,col]
            ax.spines[['top','right']].set_visible(False)
            ax.axvline(D,color='#738595',linestyle='--',lw=1.1)
            ax.axhline(0,color='#90a5b1',lw=.9,ls=':' if i==0 else '-')
            ax.yaxis.grid(True,color='#e9eef1',lw=.8)
            ax.set_axisbelow(True)
            for path, color in [('entrance',BLUE),('other_arm',COPPER),('through_turn',COPPER)]:
                pts = [(float(r['depth']),float(r[key])) for r in records
                       if int(r['tau']) == tau and r['path'] == path]
                ax.plot(*zip(*pts),lw=2.1,color=color,marker='.',ms=4.5)
            for j, a in enumerate(anchor):
                color = BLUE if j == 1 else COPPER
                ax.scatter([D],[a[key]],s=50,zorder=5,color=color,edgecolors='white',lw=1.2)
                if i == 0:
                    ax.annotate(str(j),(D,a[key]),xytext=(-14,4 if j==2 else -8 if j==1 else -12),
                                textcoords='offset points',fontsize=10,color=color,weight='bold')
            start = 6.8 if tau==-6 else 6.35
            ax.set_xlim(start, start+.73)
            if i==0:
                ax.set_ylim(-.214,.255)
                ax.set_title(r'$\tau = '+f'{tau:+d}'+r'$'+'     ·     '+f'cut at D = {D:.2f}',
                             color=INK,loc='left',fontsize=11,pad=7)
            else:
                ax.set_ylim(-.012,.815)
                ax.set_xlabel('Cut depth D')
            if col==0:
                ax.set_ylabel('Hopf jump, degree 2' if i==0 else 'Largest sampled jump')
    lines = [Line2D([],[],color=c,lw=2.5) for c in (BLUE,COPPER)]
    lines.append(Line2D([],[],color=INK,lw=0,marker='o'))
    fig.legend(lines,['From depth 6','Folded path','Fixed-depth roots 0, 1, 2'],loc='lower center',
               ncol=3,frameon=False,bbox_to_anchor=(.5,.032))
    fig.text(.5,.014,'22 × 6 grid for continuation     /     Curvature in inverse AdS radius units',
             fontsize=9,color='#506477',ha='center')
    fig.savefig(HERE/'branches.png',dpi=170)
    plt.close(fig)


if __name__ == '__main__':
    run()
