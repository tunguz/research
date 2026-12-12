# Two repeated directions and no large degree

**For maximally entangled rank-one ternary measurements at every
question product below 45, a perfect advantage requires $R+H\ge3$.**
Here $R$ counts directions repeated across inputs and $H$ counts
directions with at least three distinct perpendiculars on the opposite
side. Count the two lists separately. Combining parallel rays within
each input is allowed. The [first proof](PROOF.md) handles all cases
with $R+H\le2$ except $R=2,H=0$. This file proves that last case.
Run `python3 -B verify.py` and `python3 -B two.py` in this directory.

Use [the same basis representation and probability bounds](PROOF.md#counting-on-the-remaining-blocks).
Every ray has at most two distinct opposite neighbours. The parties
$X,Y$ have $n,m$ inputs respectively. We only need $n,m\ge3$.
Call the two repeated directions $x,y$ and take $x$ on $X$, occurring
at $r\ge2$ inputs.

## Matches

No repeated direction appears at all on the opposite side. If two
bases contain $x$, their two pairs of companions are disjoint.
Indeed a further common axis would make the bases identical and
give three repetitions. So $x$ across the table would have at least
four perpendiculars. It follows also that no opposite input has two
answers perpendicular to the same repeated ray.

As before a match is a pair of bases with a common axis. The shared
axis cannot be repeated. No input meets two matches, since either
shared axis there would have the other axis and both companions in
its own match as distinct opposite neighbours. All blocks outside
the matches have at most one zero.

Call a repeat **active** if some input carrying it belongs to a
match. At every match involving no repeats, select its common axis
on both sides and remove both inputs. This never creates external
conflicts since the selected answers already used both degrees.
If neither repeat is active, the remaining game is solved by
[Round 47's singleton theorem](../../round47/geometry/PROOF.md#singleton-blocks).

For all other matches we will use two choices.

* Selecting common axes on both sides in all matches forces the
  deletion of each active repeat elsewhere. These are the only
  external conflicts. Chosen common axes cannot conflict with
  each other since none repeats.
* Selecting the active repeats wherever they occur removes the
  corresponding inputs. This choice is used only when it is
  compatible across the two sides. A target opposite a selected
  repeat loses the answer perpendicular to it, if any. When this
  answer is the common axis of a match, the two remaining answers
  both have cap one, since each was perpendicular to the common
  axis in the removed input. We call this a special binary target.

All counted blocks after these operations have at most one zero.
Caps bound the number of controlling inputs hitting any single
answer, so when one controlling ray still repeats we allow extra
hits explicitly. Counts overestimate when additional inputs are
removed. We can pad with free inputs when needed.

## Only x is active

First put $y$ on $X$ as well. Apply both choices.

1. Select $x$ everywhere. Let $d\in\{1,2\}$ count its neighbours.
   With up to $n-r$ ternary controls, count one special binary,
   $d-1$ ordinary binaries and $m-d$ ternary targets. The repeated
   $y$ can affect at most two targets, at most one answer in each.
   Drop the cap on one answer in each of the two targets for which
   this increases the bound the most.
2. Select the common axes. Use up to $m-1$ ternary $Y$ controls
   against up to $r-1$ binary and $n-r$ ternary $X$ targets. The
   controlling side now has no repeats.

The smaller sum in `one_active` is at most $26/27$.

If $y$ is on $Y$ and $x,y$ are nonorthogonal, choice 1 works with
all ordinary caps. The controls are distinct and the neighbours of
$x$ do not repeat. The sum is at most $227/243$.

If $y$ is on $Y$ and $x\perp y$, fix the common axes. Choose $X$
uniformly. Its at most $r-1$ binary controls cannot hit any $Y$
input containing $y$. Indeed those blocks already have the $x,y$
zero and cannot be matches since $y$ is inactive. At least two such
$Y$ inputs exist. At most three binary controls can matter at any
other target since their labels lie in $x^\perp$, where a $Y$ ray
can hit at most one. This gives precisely the upper bound in
`many_neighbours(n,m,r,3)` of [the first proof](PROOF.md#no-x-on-y-at-least-three-neighbours).
For $n\le4$ the same incidence argument applies after omitting
targets containing $y$. They cannot fail since at most $n-r\le2$
controls can hit them, and the remaining targets have no repetitions.
The sum is at most $26/27$.

## Both active on the same side

Let $h$ count the inputs containing one or both repeats, so
$h\ge3$. There is at most one input containing both repeats, by
uniqueness of the third axis. Set $k=1$ if such an input belongs
to a match and $k=2$ otherwise. Then $k$ matches suffice to
account for both repeats.

* Select both repeats, resolving their possible common input by
  choosing either. Both repeats occur in the resulting choices.
  Use the $n-h$ remaining ternary controls. In the $k$ chosen
  matches start with special binary targets. Keep all $m-k$
  other targets ternary initially. At most two further slots
  need deletion, since each repeat already has a neighbour on
  its chosen match. A basis loses at most two slots. Try all
  placements of the two deletions keeping each target nonempty.
  If fewer deletions are needed, trim voluntarily.
* Select all common axes. Use $m-k$ ternary $Y$ controls. At most
  $h-k$ reduced $X$ targets remain, binary except possibly one
  singleton when the common input exists and is unmatched. Count
  $n-h$ further ternary targets.

The smaller sum in `same_side` is at most $26/27$.

## Both active on opposite sides

Write $s$ for the multiplicity of $y$ on $Y$. Set $e=0$ if a
single match involves both repeats, $e=1$ if they require separate
matches. For $x\perp y$ only $e=1$ is possible. A common axis
would be perpendicular to both, making the two bases identical
and placing a repeated ray on the opposite side.

Select all common axes. On $X$ there are at most $n-r-e$ ternary
and $r-1$ binary inputs, and on $Y$ at most $m-s-e$ ternary
and $s-1$ binary inputs. For example separate matches remove
at least one input without $x$ on $X$, namely the input opposite
the matched $y$. No repeated ray remains. Try uniform choices
in both orientations. When $x\perp y$, blocks between binary
inputs are free because the original unmatched block already
had the $x,y$ zero. So in this case only ternary controls need
to be counted at binary targets.

For $x$ nonorthogonal to $y$ also try selecting both repeats
everywhere. The two sides retain up to $n-r$ and $m-s$ inputs.
For separate matches each side has one special binary target
and at most one additional ordinary binary target. For a single
match involving both repeats, one neighbour of each repeat has
already disappeared with the match. Thus at most one ordinary
binary target per side remains. Trim ordinary ternaries to
binaries up to these limits when counting, and use both
orientations.

The least sum in `fix_matches` and, where applicable, `fix_repeats`
is at most $27/32$ for perpendicular repeats, $35/36$ for separate
matches with nonorthogonal repeats, and $20/27$ for a shared match.
This exhausts the placements.
