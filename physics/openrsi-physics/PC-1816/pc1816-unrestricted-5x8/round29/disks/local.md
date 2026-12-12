# Low-angle exclusion at spectrum (5,6,10)/21

Let the repeated eigenray $v$ carry eigenvalue $5/21$. The block on $(u,w)$ has eigenvalues $6/21$ and $10/21$. Let $p$ be the squared overlap of its larger eigenray with $u$. **Every geometry on this spectral slice with $0\le p\le 33/5000$ is excluded**, for arbitrary companion bases, any finite fifth POVM and any finite collection of Bob POVMs.

In units of the largest eigenvalue, the populations of $u,v,w$ are $3/5+2p/5,1/2,1-2p/5$ respectively and the single off-diagonal magnitude is $2\sqrt{p(1-p)}/5$. After dividing by the $w$ population, the disk proof therefore uses
$$
 x(p)=\frac{3+2p}{5-2p},\qquad y(p)=\frac{5}{2(5-2p)},\qquad
 h(p)=\frac{2\sqrt{p(1-p)}}{5-2p}.
$$
All three functions increase on the indicated interval. Write $P=33/5000$. The partition endpoints are $0,16P/32,24P/32,28P/32,30P/32,31P/32,P$. On a cell $[l,r]$ set $\Delta=x(r)-x(l)$. The verifier covers the square $[x(l),x(r)]\times[y(l),y(l)+\Delta]$ and every coherence up to a rational upper bound on $h(r)$. It verifies $y(r)-y(l)\le\Delta$ before applying the same two-plane tests as in the global gap proof. The slope resolutions increase from 16 to 96 bins per slope. No angular discretization of either companion azimuth is needed. [Coherent and clean disk bounds](PROOF.md) · [Six-cell exact replay](local.py)
