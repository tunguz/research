"""Plot the two junction tests from the saved tables."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator
import numpy as np

HERE=Path(__file__).resolve().parent
NAVY='#132940'
GRAY='#43586b'
COLORS={-6:'#146e94',4:'#ab4a29'}


def read(table):
    with (HERE/table).open() as f:
        return [{k:float(v) for k,v in r.items()} for r in csv.DictReader(f)]


def run():
    rows=read('matching.csv')+read('deeper.csv')
    cuts=read('junction.csv')
    plt.rcParams.update({'font.family':'DejaVu Sans','text.color':NAVY,
                         'axes.labelcolor':NAVY,'axes.edgecolor':'#bfccd4',
                         'xtick.color':GRAY,'ytick.color':GRAY,'font.size':11})
    fig,(a,b)=plt.subplots(1,2,figsize=(11.5,5.1),gridspec_kw={'width_ratios':[1.35,1]})
    fig.subplots_adjust(top=.74,bottom=.22,left=.083,right=.975,wspace=.24)
    fig.text(.047,.916,'The normal derivatives disagree at the join',fontsize=18,weight='bold')
    fig.text(.048,.844,'Outer minus inner extrinsic curvature in units of the inverse AdS radius',color=GRAY,fontsize=12)
    for ax in (a,b):
        ax.spines[['right','top']].set_visible(False)
        ax.grid(axis='y',color='#e3eaf0',linewidth=.9)
        ax.set_axisbelow(True)
        ax.tick_params(length=0,pad=6)
        ax.axhline(0,color=GRAY,linewidth=1)
    a.set_title('Hopf-circle component at depth 6',fontsize=12,loc='left',pad=12,weight='bold')
    b.axvspan(6.5,10,facecolor='#f2f4f8',zorder=-1)
    b.text(8.2,1.038,'Exploratory',color=GRAY,fontsize=10,ha='center')
    for tau,color in COLORS.items():
        sub=[r for r in cuts if r['tau']==tau and r['depth']==6]
        a.plot([r['mu'] for r in sub],[r['Kpsipsi'] for r in sub],color=color,lw=2.5)
        a.text(.02,sub[0]['Kpsipsi']+(.025 if tau==4 else -.048),r'$\tau = %s$'%('+4' if tau==4 else '-6'),color=color,weight='bold',fontsize=12)
        for power,n in ((4,52),(3,22)):
            sub=[r for r in rows if r['tau']==tau and r['radial']==n and r['power']==(power if r['depth']<7 else 3)]
            x=np.array([r['depth'] for r in sub])
            Y=[r['jump'] for r in sub]
            if n==52:
                b.plot(x[:4],Y[:4],lw=2,color=color)
            b.plot(x,Y,color=color,marker='o' if n==52 else 's',markersize=5 if n==52 else 10,
                   markerfacecolor=color if n==52 else 'none',markeredgewidth=1.1,
                   lw=0)
            if n==52:
                b.text(9.18,Y[-1],'%.3f'%Y[-1],va='center',fontsize=11,color=color,weight='bold')
    a.set_xlim(0,1)
    a.set_ylim(-.38,.24)
    a.set_xlabel(r'Volume coordinate $|\mu|$ from equator to axis',labelpad=9)
    a.yaxis.set_major_locator(MultipleLocator(.1))
    b.set_title('Largest sampled component jump',fontsize=12,loc='left',pad=12,weight='bold')
    b.set_xticks([3,4,5,6,7,8,9])
    b.set_xlim(2.65,10.38)
    b.set_ylim(0,1.13)
    b.set_xlabel(r'Cut depth $D$  (larger is closer to the horizon)',labelpad=9)
    fig.text(.048,.048,'Dots show the 52 × 12 grid. Open squares show 22 × 6. The deeper cuts may lie on a different branch.',
             color=GRAY,fontsize=10)
    fig.savefig(HERE/'junction.png',dpi=160,facecolor='white')
    plt.close(fig)


if __name__=='__main__':
    run()
