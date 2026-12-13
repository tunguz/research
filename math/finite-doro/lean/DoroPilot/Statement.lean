import Mathlib

/-!
# The statement of Theorem 1.1, and one loop-theoretic step of Proposition 5.2

Mathlib has no loops, so we give minimal definitions.  `FiniteDoro` is the exact statement
of Theorem 1.1.  `finiteDoro_of_Q0` in `Containment.lean`
derives it from the kernel form of Theorem 3.4. `ClassifiedQ0.lean` derives Theorem 3.4 from the
moving cases of the finite triality classification with their translation models.
Lemma 5.1 supplies the 3-group in the multiplication group. See `README.md` for the proof map.

We also formalize the first loop-theoretic step of Proposition 5.2's last paragraph: a map
`L → L` commuting with every left and right translation is a translation `x ↦ bx = xb` by a
left-nuclear element `b`.  `LoopAlgebra.lean` completes this argument (`leftNucleus_eq_nucleus`,
`commuting_map_mem_center`, `eq_id_of_commutes`, `centralizer_mlt_eq_bot`) together with the
odd-orbit block argument behind `LoopInputs.fixed_σ`.  `CanonicalTriality.lean` constructs
Glauberman's canonical triality on `Mlt(L)`, `G = [G, S]`, `c³ = 1`, and the ambient group
`Mlt(L) ⋊ S₃`.  The argument in `Containment.lean` combines these results with Lemma 5.1
to supply the `LoopInputs` used in `LowerCentral.lean`.
-/

namespace Doro

/-- A loop: a binary operation with two-sided identity and bijective translations. -/
class Loop (L : Type*) extends Mul L, One L where
  one_mul : ∀ x : L, 1 * x = x
  mul_one : ∀ x : L, x * 1 = x
  left_bij : ∀ a : L, Function.Bijective (fun x => a * x)
  right_bij : ∀ a : L, Function.Bijective (fun x => x * a)

/-- A Moufang loop: `(xy)(zx) = (x(yz))x`. -/
class MoufangLoop (L : Type*) extends Loop L where
  moufang : ∀ x y z : L, (x * y) * (z * x) = (x * (y * z)) * x

variable (L : Type*) [MoufangLoop L]

/-- The commutant `C(L) = {c : cx = xc for all x}`. -/
def commutant : Set L := {c | ∀ x : L, c * x = x * c}

/-- The nucleus: elements associating with every pair in all three positions. -/
def nucleus : Set L :=
  {a | ∀ x y : L, (a * x) * y = a * (x * y) ∧ (x * a) * y = x * (a * y) ∧
    (x * y) * a = x * (y * a)}

/-- **Theorem 1.1** (the finite case of Doro's conjecture), as a proposition.
If `L` is a finite Moufang loop with trivial nucleus, then its commutant is trivial. -/
def FiniteDoro : Prop :=
  ∀ (L : Type) [MoufangLoop L] [Finite L], nucleus L = {1} → commutant L = {1}

variable {L}

/-- **Proposition 5.2, last paragraph (loop part).**  If a map `f : L → L` commutes with every
left and right translation, then with `b = f 1` we have `f x = b x = x b` and
`b (x y) = (b x) y`; so `b` lies in the commutant and in the left nucleus.  `LoopAlgebra.lean`
completes the paragraph: it derives `f 1 ∈ commutant L ∩ nucleus L` (`commuting_map_mem_center`),
`f = id` when `Nuc(L) = 1` (`eq_id_of_commutes`), and
`Subgroup.centralizer (mlt L : Set (Equiv.Perm L)) = ⊥` (`centralizer_mlt_eq_bot`) directly
without invoking coincidence of nuclei; it also proves that the three nuclei coincide
(`leftNucleus_eq_nucleus`, `middleNucleus_eq_nucleus`, `rightNucleus_eq_nucleus`), giving the
one-sided sharpenings `eq_id_of_commutes_right` (right translations alone) and
`eq_id_of_commutes_left` (left translations alone).  `CanonicalTriality.lean` constructs the
canonical triality and ambient group `Mlt(L) ⋊ S₃`. The final argument in `Containment.lean`
instantiates `LoopInputs.center` with this centralizer result. -/
theorem commuting_map_is_translation (f : L → L) (hL : ∀ y x, f (y * x) = y * f x)
    (hR : ∀ y x, f (x * y) = f x * y) :
    (∀ x, f x = f 1 * x ∧ f x = x * f 1) ∧ (∀ x y, f 1 * (x * y) = (f 1 * x) * y) := by
  have h1 : ∀ x, f x = x * f 1 := fun x => by
    have := hL x 1; rwa [Loop.mul_one] at this
  have h2 : ∀ x, f x = f 1 * x := fun x => by
    have := hR x 1; rwa [Loop.one_mul] at this
  refine ⟨fun x => ⟨h2 x, h1 x⟩, fun x y => ?_⟩
  rw [← h2, ← h2, hR]

end Doro
