# Independent axial tilts over the entire angular chart

Let $u,v$ be the two perpendicular repeated rays. For each of the four companion bases, write $z$ for the axial Bloch component of either of its outcomes. There is a surviving Alice word for every shared state, any finite fifth Alice POVM and any finite collection of Bob POVMs whenever
$$
                 |z|\le \frac{29999}{449970001}
$$
in all four bases. The four axial tilts are independent, and the equatorial azimuths may have any values. Thirteen of the fourteen angular rectangles admit a larger axial range. [Exact verifier](verify.py) · [Per-rectangle integer shifts and ranges](shifts.json)

For each plane let $\alpha$ denote the acute separation of the two projected unoriented Bloch axes and $t=100\tan(\alpha/4)$. Choose the equatorial midpoint phases in the two planes as in the [angular certificate](../PROOF.md). In a pair through anchor $e_k$, each selected companion ray has the form
$$
              e_{1-k}+s\,r\,e^{i\sigma\alpha/2}w ,
$$
up to normalization. Here $\sigma=-1,+1$ distinguishes the settings and $s=\pm1$ the projected direction of the outcome. The other outcome has $s$ replaced by $-s$ and $r$ by $1/r$. The axial component has magnitude $|1-r^2|/(1+r^2)$. Thus the displayed bound is equivalent to $14999/15000\le r\le15000/14999$.

For each old rectangle the verifier chooses an integer $n$ and tests its symmetric ratio interval $[(n-1)/n,n/(n-1)]$. The table counts closed unit angular cells certified at each bound across the old rectangles and their transposes. Each cell is intersected with the physical chart.

| $n$ | Cells admitting the indicated interval |
|---:|---:|
| 200 | 325 |
| 500 | 1,283 |
| 1,000 | 1,729 |
| 2,000 | 1,761 |
| 15,000 | 1,764 |

## The nine matrix inequalities for each moving slot

The nominal arc witnesses are $H_W$ and $M$ on the coefficient and marginal coordinate spaces, respectively. For each word choose the recorded nonnegative integer $d_W$ and use $H'_W=H_W+d_W I$. This preserves the nominal anchor and fifth-slot kernel restrictions. The verifier separately checks the strictly positive averaged residual with the *shifted* sum $\sum H'_W$. The two or three marginal endpoint signs for the same $M$ are checked in the nominal replay.

A spanning matrix $Q(t,r)$ for a companion perpendicular is obtained by tensoring $I_6$ with the two columns
$$
       100e_k,\qquad r(100-i\sigma t)e_{1-k}-s(100+i\sigma t)w.
$$
This has full column rank and is separately affine in $t$ and $r$. On a parameter rectangle it is the bilinear interpolation of its four corner matrices $Q_{ij}$ for $i,j\in\{0,1\}$. The Gram matrix $Q^*H'_WQ$ has a Bernstein expansion of degree two in each parameter. Up to positive normalization its control at indices $(a,b)$ is
$$
             \sum_{i+k=a,\,j+l=b} Q_{ij}^*H'_W Q_{kl} .
$$
All nine controls are strictly positive definite on each moving slot. The verifier uses a common positive integer scale for all four corner matrices, including the unaffected anchor column. It checks the controls by fraction-free leading principal minors. The physical angular endpoint $100(\sqrt2-1)$ is less than $41.422$, which permits clipping the final angular cells at that rational upper bound.

Each of the prescribed slots is tested on its own interval. The four ratios may consequently vary independently. The anchor sign changes permute companion outcomes and can invert their ratios during relabelling. Complex conjugation can exchange the centered settings, and the optional anchor swap exchanges the two planes. These operations preserve the ratio interval and leave the angular parameters in the original rectangle whenever its certificate uses the swap. Applying each symmetry to the whole putative strategy and selecting the word in its transformed labelling therefore gives $\operatorname{tr}(H'_W V)\ge0$. The averaged residual and negative marginal endpoint signs give the same contradiction as in the equatorial proof. [Moment and symmetry argument](../PROOF.md)

Run this from the directory containing the [verifier](verify.py).

    python3 -B verify.py
