# Maximal entanglement, one repeated direction and one large degree

**Theorem.** Use rank-one ternary measurements on a maximally entangled
two-qutrit state. If the product of the input counts is below 45, at
most one direction repeats across inputs and at most one direction
has three or more distinct perpendiculars on the other side, then
the support has a deterministic response. **The large-degree direction
can differ from the repeated direction**, including being on the other
side. In the absence of repetitions even **two** large degrees are
allowed. Counts are on the two local lists separately.

This also applies to measurements that become rank-one triples after
combining parallel rays. The hypothesis on the state matters. After
conjugating one side in Schmidt coordinates, the triples are orthonormal
bases with joint zeros given by ordinary perpendicularity.

Run `python3 -B verify.py` for all finite steps. It includes the
[Round 47 block check](../../round47/geometry/PROOF.md).
Use `--local` to check only the new rational bounds.

## Setup

A side with one or two inputs can choose mutually nonperpendicular
rays. Every opposite basis can answer them, since the basis expansion
of a nonzero inner product has a nonzero term. With no repetition
the result is [already proved](../../round47/geometry/PROOF.md#maximally-entangled-ternary-measurements).
Write $X$ for the side with the repeated direction $x$, $Y$ for the
other side, $n,m$ for their input counts respectively, $r\ge2$ for
the number of $X$ bases containing $x$. Call those the marked bases.
Their other $2r$ directions are private. They are distinct, in
$x^\perp$. Any direction other than $x$ can be perpendicular to at
most one private direction. Call a direction of degree at least
three high. There is at most one.

An input pair is a **match** if the bases have a common axis. It then
has four zeros, or six for identical bases. Every other block has
at most one zero, by the unitary block check. The single-zero bound
will be used even on blocks with answers deleted.

Suppose first that no $Y$ basis contains $x$. Each $Y$ basis contains
at most one neighbour $z$ of $x$, since the complement of two such
rays would be $x$. Let $d$ be the number of these neighbours.
The matches form a matching of inputs. Indeed no common axis in a
match can be $x$. If a basis shared two different axes with two
other bases, each of these axes at the first basis would be
perpendicular to the other shared axis and its two opposite companions
in its own match. These are three distinct directions because the
other shared axis cannot repeat. This would give two high directions.
The same axis cannot serve two matches either.

In a match outside the marked bases choose a common axis on both
sides when neither of its copies is high. Each chosen ray has spent
its degree on the two opposite companions in the match. The two
companions on $X$ cannot include $x$, so there is no external
conflict. Remove those two inputs. This always handles identical
bases, and leaves at most one **exceptional match** outside the
marked bases, whose only common axis has a high copy. Bounds below
may overcount the remaining inputs by retaining the original budgets.

## Counting on the remaining blocks

Choose answers independently and uniformly on one side, called the
controls. An opposite input fails if all its answers are hit by
forbidden pairs. Only blocks with at most one forbidden pair will
be counted. For a target with $t$ answers, let $o_i,j_i$ count ternary
and binary controls able to hit its $i$th answer. Each control
contributes to at most one answer there, so the failure probability is
$$
 \prod_{i=1}^t \big(1-(2/3)^{o_i}(1/2)^{j_i}\big).
$$
With up to $u$ ternary and $b$ binary controls, `peak(t,u,b)` maximizes
this expression over $\sum o_i\le u,\sum j_i\le b$ and $o_i+j_i\le2$.
Use cap one when a degree has already been spent, and `high=True`
to allow one answer without the cap. Whenever a cap is used, the
opposite controlling directions for an answer are distinct. In
particular, $x$ is never used as a random control against a capped
$Y$ answer. A sum of upper bounds strictly below one yields a
response by the union bound.

## No x on Y, at least three neighbours

Here the only high ray is $x$. Without a match involving a marked
basis the [singleton block theorem](../../round47/geometry/PROOF.md#singleton-blocks)
solves the remaining game. Otherwise choose every marked match at its
common axis. Its $Y$ ray is $z$, whose two forbidden directions are
$x$ and the other private ray of that match. Its $X$ ray is compatible
everywhere outside the match. Delete $x$ at every other marked input.

Use the remaining $X$ inputs as controls, at most $n-r$ ternary
and $r-1$ binary. No binary control can hit a $Y$ input containing
a $z$. Such a hit, together with the original zero against $x$, would
make another match. Thus at most $m-d$ targets can see binary controls,
and at most three binary controls can matter per target since no
ray can hit two private directions. At most $d-1$ further targets
need the ternary-only bound. For $n\le4$ there are at most three
remaining controls. A failing target needs three incidences and
fails with probability at most $1/8$. The total number of incidences
is at most $6(n-1)$. The check `many_neighbours` gives at most
$26/27$ over all the cases.

## No x on Y, at most two neighbours

Let $s=1$ if some marked basis has a match, and $s=0$ otherwise.
When $s=0$ and there is no exceptional match, use the singleton
block theorem. If $s=0$ and the exceptional match has no $z$ on $Y$,
discard its two copies of the common axis. This leaves a binary
pair with a free mutual block. The two surviving labels on each side
have spent one degree on the discarded opposite axis. They have
at most one external forbidden cell each, since the two $Y$ labels
do not hit the repeated $x$. The
[short-pair theorem](../../round47/geometry/PROOF.md#one-short-pair)
applies. This exhausts $d=0$.

For the other cases first choose $x$ on **every** marked basis,
removing all $z$ on $Y$. A marked match yields a special binary
target on $Y$. Each of its remaining answers already spent one
degree on the common $X$ axis, so it has cap one unless high.
When $s=1$ we only use this improvement at one such match.

**No exceptional match.** Here $s=1$. Use up to $n-r$ ternary $X$
controls. The targets are one special binary, $d-1$ ordinary binaries
and $m-d$ ternaries. With the regular caps the sum is at most
$227/243$. The check `ordinary_case` also tries one uncapped
answer on any one target. The only parameters where that sum
could reach one are $(n,m,r,d)=(8,5,2,2)$.

In that case we need only handle a high $Y$ answer which survived
the choice of $x$. Instead choose all marked matches on their
common axes and delete $x$ on every remaining marked input. The
selected $Y$ rays are $z$'s, so none is the surviving high ray.
They have no external conflicts after deleting $x$. There are at
most six ternary and one binary $X$ controls. Count up to four
ternary targets with at most one high answer in total. This suffices.

**An exceptional match.** Discard its two copies of the shared axis
as well as the deletions for choosing $x$. Call it kind 0 if there
was no $z$ on this $Y$ input, kind 1 if $z$ was the common axis,
and kind 2 if $z$ was a different answer. The remaining $X$ input
is binary. Its mutual block with the remaining $Y$ input is free,
and its two answers have at most one external incidence each.
The $Y$ input is a pair in kinds 0 and 1 and a singleton in kind 2.
Each surviving $Y$ answer also has cap one. No high ray remains.

Use up to $n-r-1$ ternary controls and this one binary control.
Apart from the exceptional target count $s$ special binaries,
$d-s-\mathbf{1}_{\mathrm{kind}\ne0}$ ordinary binaries and
$m-d-\mathbf{1}_{\mathrm{kind}=0}$ ordinary ternaries. Sum their
ternary-only bounds and the two largest possible increases from the
binary control. Include the exceptional target using only ternary
controls. In `exceptional_pair` this succeeds except possibly
when $s=0$, kind 2, $d=2$ and $n\ge7$.

For these last cases keep the exceptional $Y$ singleton fixed
but restore $x$ as an option on all marked bases and restore
the other $z$ on $Y$. The singleton has at most one external
neighbour, which cannot be $x$. Delete that neighbour if present,
leaving at most one further binary $X$ input. One may voluntarily
trim a ternary input to two for this bound, or pad with a free
binary input if necessary. Use the other $m-1$ ternary $Y$ inputs
as controls. The exceptional binary $X$ input has failure probability
at most $1/9$ by its spent degrees. Count one further binary target
and up to $n-2$ ternary targets with regular caps. There are no
repetitions on the controlling side. The largest resulting sum is
$227/243$.

## The same axis occurs also on Y

Let $D$ be the unique $Y$ basis containing $x$. Its $x$ has at least
$2r$ distinct private neighbours on $X$, so is the only high ray.
The $X$ direction $x$ has used its two neighbours on $D$. No
other $Y$ basis can match a marked basis, since a common private
axis would be another neighbour of $x$. Also $D$ cannot match an
unmarked basis. A common axis other than $x$ at $D$ would have
$x$ and the two unmarked companions as three different neighbours.
Outside $D$ and the marked bases all matches can be chosen and removed.
Their common axes have no external conflicts, by the spent degrees
and absence of repetitions in the two matched bases.

First delete all copies of $x$ on both sides. This leaves $r$
binary $X$ inputs and one binary $Y$ input. If $D$ is identical
to a marked basis, choose a common private axis there on both
sides and remove the pair. The only possible external conflicts
were with $x$. Otherwise all mutual blocks between these binary
inputs are free, since an extra perpendicularity in $x^\perp$ would
identify the two bases up to permutation.
Each binary answer has spent one degree against $x$ and has at
most one remaining incidence. Use either of these two bounds.

* Choose $X$ uniformly. The short $Y$ target costs at most $1/9$.
  Each of the $m-1$ ordinary targets sees at most $n-r$ ternary
  and $\min(3,r)$ binary controls, by the private plane property.
* Choose $Y$ uniformly. Each short $X$ target costs at most $1/9$.
  At most two of the $n-r$ ordinary targets can see the binary
  control, in addition to up to $m-1$ ternary controls.

A third choice is to select $x$ everywhere it occurs, including on
$D$. The other $Y$ inputs are untouched. Each other $X$ input
loses at most one ray, since two perpendicular to $x$ would imply
the third is $x$. Trim to two at every such input and count at
most $n-r$ binary controls against $m-1$ ordinary targets.
The least of the three bounds in `shared_x` is at most $712/729$
throughout. This completes both orientations for every product below 45.

## Two large degrees without repetitions

Suppose instead there are no repetitions and up to two high
directions. Use the same block classification. A pair of identical
bases meets no other match and has a common axis with neither copy
high. Choose that axis. In general a match with an ordinary common
axis on both sides can be removed by choosing that axis because
both copies have exhausted their degrees.

If one input meets two matches, the two corresponding common axes
there must both be high. Each is perpendicular to its two opposite
companions and also to the common axis of the other match. This
uses both high directions. No third match meets that input, and no
other input meets two matches. Call the side with the double match
$X$ and its size $n$, the other $Y$ with size $m$. Choose the third
axis at the doubly matched input. It conflicts only with the two
opposite common axes. Delete those, leaving two binary $Y$ inputs.
Each of their answers already spent a degree against the corresponding
discarded common axis on $X$. Choose the remaining $X$ inputs uniformly.
The resulting sum satisfies
$$
  2/9+(m-2)\,\texttt{peak}(3,n-1) \le 662/729.
$$

Otherwise the matches are disjoint. After the safe choices, zero
remaining matches allow the singleton theorem. For one remaining
match, discard the common axis on both sides. If neither residual
binary input has a high answer, the short-pair theorem applies.
There is just one other possibility, a high companion on one side
$X$, since at least one discarded answer is high.

In this last case choose the low companion at this $X$ input.
The other input of the match remains binary, with cap one per
answer. The chosen companion can hit at most one further $Y$ answer,
since it has already spent one degree against the discarded axis.
Delete that answer. Allow a second binary $Y$ target by trimming
or padding if needed. All remaining $X$ inputs are ternary, all
blocks between the remaining inputs are singleton or free, and all
surviving rays are low. Test both orientations.

* With $X$ controls, count one binary target with cap one, one
  ordinary binary, and $m-2$ ternaries.
* With $Y$ controls, let $i,j$ count ternary targets receiving
  two, one binary controls respectively. The two binary inputs
  have at most two and four incidences respectively. Hence
  $i\le2$, $2i+j\le6$. Count up to $n-1$ targets and allow
  $m-2$ ternary controls at each.

The better bound in `one_match` is at most $227/243$.

For two remaining matches, discard the shared axes on both sides.
This removes both high directions. The two binary inputs on each
side have at most one external incidence per answer, and each
mutual block of a matched pair is free. Let the smaller side $X$
have $n$ inputs before removals and the other $m$. Use $X$ as
controls. Let $i$ count binary $Y$ targets reached by a binary
control, $j,k$ count ternary targets reached by two, one respectively.
A binary target can see at most one binary control, since its own
match is free and the other block is singleton. There are at most
four such incidences, so $i+2j+k\le4$. Sum the corresponding failure
bounds over two binary and up to $m-2$ ternary targets, allowing
$n-2$ ternary controls. The largest sum in `two_high` is $73/81$.
