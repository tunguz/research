"""Cover [K_lo, K_hi] by K-intervals on which the block lemma constants are certified (arb).
For each interval the upper root m(K) is enclosed by one ball and every bound holds for all K in it.
Output: one line per interval with the guaranteed Q0 (lower bound), A_x, A_xi (upper bounds), q-budget.
Usage: python cover_block.py OUTFILE [K_lo K_hi]"""
import sys, json
from block_lemma import *
L,Xb,Xi,ax,axi=1e-3,1e-3,5e-3,2.0,1.0
LX,LXI=20.0,33.0   # exit-chart gradient budget (floating-point values 13.2, 21.7 times 1.5)
out=sys.argv[1]; Klo=float(sys.argv[2]) if len(sys.argv)>2 else 1e-6; Khi=float(sys.argv[3]) if len(sys.argv)>3 else 0.034
edges=[]
k=Klo
while k<1e-3: edges.append(k); k*=10**0.25
k=1e-3
while k<Khi-1e-12: edges.append(k); k=round(k+(2.5e-4 if k<0.02 else 1e-4),10)
edges.append(Khi)
rows=[]; allok=True
def run(a,b,depth=0):
    global allok
    D=setup(a,b)
    o,ok=constants(D,L,Xb,Xi,ax,axi,Lx=LX,Lxi=LXI)
    good=all(ok.values()) and o['Q0']>0 and o['Q']>0
    if not good and depth<3:
        mid=(a+b)/2; run(a,mid,depth+1); run(mid,b,depth+1); return
    allok&=good
    r=dict(K=[a,b],ok=good,Q0_lo=float(o['Q0'].lower()),Q_lo=float(o['Q'].lower()),qphi_lo=float(o['q_phi'].lower()),A_x=float(o['A_x'].upper()),A_xi=float(o['A_xi'].upper()),
           expint=float(o['expk1Sigma'].upper()),g_l=float(o['g_l'].lower()),W_b=float(o['W_b'].upper()),
           a_xi=float(o['a_xi'].lower()),gamma=[float(D['g'].lower()),float(D['g'].upper())],omega=[float(D['w'].lower()),float(D['w'].upper())])
    rows.append(r)
    print('K=[%.3g,%.3g] ok=%s Q>=%.4g q_phi>=%.4g Q0>=%.4g A_x<=%.3g A_xi<=%.3g e^int<=%.3g g_l>=%.3g a_xi>=%.3g'%(a,b,good,r['Q_lo'],r['qphi_lo'],r['Q0_lo'],r['A_x'],r['A_xi'],r['expint'],r['g_l'],r['a_xi']),flush=True)
for a,b in zip(edges[:-1],edges[1:]): run(a,b)
json.dump(dict(block=dict(L=L,Xb=Xb,Xi=Xi,alpha_x=ax,alpha_xi=axi,Lx_budget=LX,Lxi_budget=LXI),all_ok=allok,rows=rows),open(out,'w'),indent=1)
print('ALL OK' if allok else 'SOME INTERVALS FAILED')
