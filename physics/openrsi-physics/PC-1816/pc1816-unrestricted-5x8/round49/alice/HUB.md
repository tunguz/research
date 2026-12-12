# Extra Alice outcomes on an input containing a high direction

Both high directions are on Alice. This branch assumes at least one
input containing such a direction has more than three distinct answers.
It allows other extra answers anywhere. The starting records are the
ordinary cover $B$, the two sets of hub marks $X,Y$ required in $B$,
the two lists of exact residuals $E,F$ outside $B$, and the candidate
extra masks from [trials.cpp](trials.cpp). The routine
[hub.py](hub.py) takes these same records as the other branches.

## Checking one extra answer at a time

Fix a candidate in a hub input. Give it two ordinary incidences by
padding any missing positions with fresh labels. An actual new position
outside the original selected list is represented by one such label.
Test the words using this candidate and ordinary answers from the four
other selected inputs. For each word missed by $B$, some whole Bob
input $H$ must be contained in the positions it hits outside $B$.
Try every subset of size at least three independently for each word.

If $H$ meets an exact residual $R$ in $E$ then $R$ belongs to this
same input, since Bob positions are distinct across inputs. Hence
$R\subseteq H$ and all positions of $H\setminus R$ are hit by the
first hub. Apply the same test for $F$ and the second hub. Combine
these forced incidences with $X,Y$. A position hit by an ordinary
answer cannot also meet both hubs. No position on a hub can have two
ordinary neighbours. No hub can share two positions with the same
ordinary answer, by uniqueness of the common perpendicular. Reject
the candidate if any missed word has no compatible $H$.

The records that survive have the following properties, checked
directly by the replay.

* The two hubs are on different inputs. Call them $p,q$, with $p$ on
  the input $i$ having the candidate extra answer.
* Only input $i$ can have any extra answers. In particular the other
  four Alice measurements are complete.
* Every ordinary incidence from the three inputs without a hub is in
  $B$. This holds even for the padded lists.

## A binary measurement in place of the remaining Bob inputs

Enumerate the actual hub marks on $B$, extending $X,Y$ and checking the
same degree and common-perpendicular rules. Discard candidate masks
intersecting either set of marks, since the position already has an
ordinary neighbour. Skip marks that leave no possible extra answer.
Represent input $i$ by its three selected answers and all remaining
candidate masks together. Several actual extra answers with the same
mask are allowed.

For each represented answer $h$ at $i$, try all words containing $h$
and $q$. If $B$ misses even one, some other whole Bob input blocks
it. None of the other three chosen answers has any incidence outside
$B$. Every position of the blocking input is therefore perpendicular
to $h$ or $q$. Writing its rank-one sum as $G$ gives
$$
 h^*Gq=\sum_b (h^*b)(b^*q)=0.
$$
This implication holds for **every** actual answer represented by
that mask. If all represented answers satisfy it, input $i$ cannot
span because $Gq\ne0$.

Otherwise keep the whole inputs of $B$ and add one binary Bob input.
Take $P$ to be the orthogonal projector onto $G^{1/2}q$. Its two
conditional operators are
$$
 G^{1/2}PG^{1/2},\qquad G^{1/2}(I-P)G^{1/2}.
$$
They are positive and sum to $G$. The first gives zero against all
the marked $h$, the second against $q$. The verifier also checks
that $B$ already blocks every represented word avoiding $q$.

Merge any Alice answer of input $i$ into one requiring a subset of
its zeros, adding positive effects. Apply the same rule within Bob
inputs and remove duplicate Bob inputs. Unused candidate labels may
be given zero effect. A perfect strategy on the original instance
would induce a perfect strategy on the resulting game. No selected
proper subset of a measurement is assumed complete.

## Exact replay counts

| Hub inputs | Records with candidates | Candidate masks | Records left | Masks left | Records giving games | Mark choices giving games |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 77 | 129 | 0 | 0 | 0 | 0 |
| 2 | 369 | 666 | 132 | 321 | 35 | 84 |

The 84 games give four canonical keys. All four have integer
[joint loss certificates](../../round44/PHASES.md) in
[hub.json.gz](hub.json.gz) with least certified sum $67261/1000000$.
The [main verifier](verify.py) rebuilds the keys and checks the
certificates.
