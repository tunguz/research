"""Exploration (certified constants, floating-point exit budget): scan larger blocks (L, Xi) and cones.
For each candidate the block-lemma inequalities are checked with arb (block_lemma.constants), and Q is evaluated with an
exit-chart budget scaled from the floating-point values at (L, Xi) = (1e-3, 5e-3) (Lx ~ 13, Lxi ~ 22) by (Xi/5e-3)/(L/1e-3).
Prints the five candidates with the largest L*Xi^2 (the deep half-width d1 scales roughly like L*Xi^2).
Usage: python scan_blocks.py"""
import sys, itertools
from block_lemma import *
for K in (0.02,0.034):
    D=setup(K,K); best=[]
    for L,Xi,ax,axi in itertools.product([1e-3,1.5e-3,2e-3,3e-3],[5e-3,7e-3,1e-2,1.4e-2],[0.3,1.0],[0.15,0.4,1.0]):
        Xb=L
        try: o,ok=constants(D,L,Xb,Xi,ax,axi)
        except AssertionError: continue
        if not all(ok.values()): continue
        # float-estimated exit gradients scaled from (L,Xi)=(1e-3,5e-3): Lx~13, Lxi~22 (K=0.034)
        sc=(Xi/5e-3)/(L/1e-3); Lx,Lxi=13*sc,22*sc
        Q=o['Q0']-Lx*o['A_x']-Lxi*o['A_xi']
        if Q>0.3*o['Q0']: best.append((L*Xi**2,L,Xi,ax,axi,float(o['Q0'].mid()),float(Q.mid())))
    best.sort(reverse=True)
    print('K',K); [print('  LXi^2=%.2e L=%g Xi=%g ax=%g axi=%g Q0=%.0f Q=%.0f'%b) for b in best[:5]]
