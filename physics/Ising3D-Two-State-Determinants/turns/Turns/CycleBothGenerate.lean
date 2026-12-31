import Turns.CycleBothPair

/-! # Closure of the projected run expansion under integral linear combinations -/

noncomputable section
namespace Turns.CycleBoth
open PowerSeries
open Walk (Laurent Site Ray)
open Decay (BoundedAtInfinity runs)

variable {R : Type*} [CommRing R]

def scalar : R →+* (Laurent R)⟦X⟧ := C.comp AddMonoidAlgebra.singleZeroRingHom

def chain (s : Ray) (a : R) := phase s (Decay.run a)

inductive Generated : (Laurent R)⟦X⟧ → Prop
  | zero : Generated 0
  | one : Generated 1
  | add {f g} : Generated f → Generated g → Generated (f + g)
  | scale (a : R) {f} : Generated f → Generated (scalar a * f)
  | run (s : Ray) (a : R) {f} : IsUnit a → Generated f → Generated (chain s a * f)

theorem ct_zero : ct (0 : (Laurent R)⟦X⟧) = 0 := by
  apply PowerSeries.ext
  simp [coeff_ct]

theorem ct_add (f g : (Laurent R)⟦X⟧) : ct (f + g) = ct f + ct g := by
  apply PowerSeries.ext
  simp [coeff_ct, AddMonoidAlgebra.coeff_add]

theorem ct_scale (a : R) (f : (Laurent R)⟦X⟧) : ct (scalar a * f) = C a * ct f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ct, scalar, RingHom.comp_apply, coeff_C_mul, coeff_C_mul, coeff_ct]
  change (AddMonoidAlgebra.single (0 : Site) a * coeff (2 * n) f).coeff 0 = _
  rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

private theorem chain_prod (s : Ray) (a : R) (A : Ray → List R) :
    chain s a * ∏ j, phase j (runs (A j)) =
      ∏ j, phase j (runs (if s = j then a :: A j else A j)) := by
  have hprod : (∏ j, (if s = j then chain s a else 1)) = chain s a := by simp
  rw [← hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : s = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, Decay.runs_cons, phase_mul]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

private theorem Generated.bounded_aux {f : (Laurent R)⟦X⟧} (hf : Generated f)
    (A : Ray → List R) (hA : ∀ s, ∀ a ∈ A s, IsUnit a) :
    BoundedAtInfinity (ct (f * ∏ j, phase j (runs (A j)))) := by
  induction hf generalizing A with
  | zero =>
    rw [zero_mul, ct_zero]
    exact .zero
  | one =>
    rw [one_mul]
    exact paired_bounded_axes A hA
  | add hf hg ihf ihg =>
    rw [add_mul, ct_add]
    exact (ihf A hA).add (ihg A hA)
  | scale a _ ih =>
    rw [mul_assoc, ct_scale]
    exact (BoundedAtInfinity.constant a).mul (ih A hA)
  | run s a ha _ ih =>
    rw [mul_comm (chain s a), mul_assoc, chain_prod]
    refine ih (fun j => if s = j then a :: A j else A j) ?_
    intro j
    split
    · exact List.forall_mem_cons.mpr ⟨ha, hA j⟩
    · exact hA j

/-- Any finite linear combination of products of arbitrary unit-weight
straight runs projects to a rational series bounded at infinity. -/
theorem Generated.bounded {f : (Laurent R)⟦X⟧} (hf : Generated f) :
    BoundedAtInfinity (ct f) := by
  simpa [runs, phase_one] using hf.bounded_aux (fun _ => []) (by simp)

end Turns.CycleBoth
