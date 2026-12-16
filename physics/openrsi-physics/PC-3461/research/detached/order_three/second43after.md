# A high sample after the second left zero

Consider the negative-sign order-three comparison in
[second43.md](second43.md), with the same axes, units,
variables, and \(0<K\le1/2048\). The left quadratic cut
still lies **between the first and second left zeros** and
satisfies every inequality of that comparison. Allow the high
sample to lie **between the second and third left zeros** if
\[
  G>.8,\qquad A,U>0,\qquad r<-1.9,\qquad
  -.15<V<0,\qquad GH<3/128.
\]
These conditions also suffice for a nonzero angular differential
at a regular non-affine match. This extra criterion is
computer-assisted and outside Lean.

## Right target and the ordering of the cuts

On reversal the sample itself becomes the target. It lies
strictly between the first and second right zeros, with
\[
  G>.8,\qquad A<0,\qquad U>0,\qquad r>1.9,\qquad
  0<V<.15,\qquad GH<3/128.
\]
Here \(G,U,GH\) are invariant, and \(A,r,V\) reverse sign.
The energy and log concavity give \(t=(\log GH)_s>0\)
throughout the preceding right interval. The [large-axis
exclusion](second43.md#excluding-high-initial-warp-analytically) needs at least one right zero before
the target, as there are no zeros on the initial high segment.
It applies unchanged, leaving \(0<g<15/16\).

The [new sweep](second43after.py) keeps definite sign samples
less than .80 apart. At a sample between right zeros one and
two, it checks the right quadratic cut **before** any exclusions
that rely on the target still being ahead. This cut can be
on either side of the target. In the global left orientation
the right cut necessarily lies between left nodes two and
three. Exactly one node separates it from the left cut. Thus
the [fixed-\(Q\) comparison](second43.md#the-other-right-axes)
applies independent of the ordering of the right cut and the
target. The matrix and all inequalities on both cuts are
unchanged.

## Guaranteeing that a target has not been missed

Before right node one all target-dependent exclusions remain
valid. In particular if \(U\le0,\ A<0\) then \(G_x\) decreases
until that node and lies below a negative chord thereafter
up to the target. This uses the negative inward sign before
node one and \(G_{xxx}>0\) on the next lobe.

Between right nodes one and two, if the right cut does not
succeed, the solver requires
\[
    U\le0\qquad\text{or}\qquad
    (G>.34,\ A<0,\ V>.15)
\]
before using any target-dependent test. Indeed, suppose the
target had already been reached on this lobe. Then \(G_{xx}\)
is strictly increasing, so \(U>0\) from the target through the
sample. In the second alternative, \(G_x\) is increasing to
a negative value. Consequently \(G>.34\) on that entire segment,
and \(r>0\) persists since \(r_s=6G-2-r^2/2\) is positive at
\(r=0\). Thus
\[
                 V_s=-10U-3rV/2<0,
\]
which contradicts \(V<.15\) at the target and \(V>.15\) at
the sample. Both alternatives place the target strictly later.

The remaining target-dependent tests are therefore applied
strictly before the target. The same-lobe monotonicity tests
in [second43.md](second43.md#the-other-right-axes) use
\(G_{xxx}>0\) between the sample and the target and
\(A<0,\ r>1.77,\ G>.80\) at the target, all of which hold
here. All unresolved or untracked cases require subdivision.
The reverse sweep never uses a target-dependent test at or
beyond the second reverse zero.

## Replay

The [reverse records](second43after_reverse.txt) tile the
same starting grid as the earlier sweep. The 24 panels account
for 104,485,595 states and 1,044,278 quadratic comparisons.
From PC-3461 run
with Python assertions enabled, SymPy, and C++20 Clang.

~~~sh
python3 -B research/detached/order_three/second43after.py --records-only
python3 -B research/detached/order_three/second43after.py --jobs 6
~~~

The second command also checks two nested tilted boxes in
column 98 on \(2^{-19}\le K\le2^{-18}\). The ordinary
second-zero solver returns unresolved after 94 and 89 states.
The additional comparison succeeds on both after 63 states.
The [negative-sign cover](negative43.py) uses this comparison
on its `after` panels. These two examples compare the tests at
fixed subdivision and step settings. They leave open whether
the earlier comparison could succeed with other settings.
