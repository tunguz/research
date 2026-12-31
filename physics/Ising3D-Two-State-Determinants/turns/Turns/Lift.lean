import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Turns.LiftTaylor

/-!
# Lifting an integral polynomial system at a smooth residue point

The rows are equations, and `e` selects one column per row from the ambient
variables. A single Newton correction solves the equations modulo the square
of the previous modulus, changing only the selected coordinates. Over the
p-adic integers the determinant remains a unit in the entire residue class.
Compactness then gives an exact root, with every other coordinate frozen.
-/

namespace Turns.Lift

open MvPolynomial

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant of the selected square submatrix of formal partial derivatives. -/
noncomputable def minor (F : ι → MvPolynomial σ ℤ) (e : ι → σ) : MvPolynomial σ ℤ :=
  (Matrix.of fun i j => pderiv (e j) (F i)).det

theorem aeval_minor {R : Type*} [CommRing R] (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (x : σ → R) :
    aeval x (minor F e) = (Matrix.of fun i j => aeval x (pderiv (e j) (F i))).det := by
  rw [minor, AlgHom.map_det]
  rfl

/-- One Newton correction in any commutative ring. It requires the selected
determinant to be a unit, but the modulus `a` need not be cancellable. -/
theorem newton {R : Type*} [CommRing R] (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (x : σ → R) (a : R) (hF : ∀ i, a ∣ aeval x (F i))
    (hJ : IsUnit (aeval x (minor F e))) :
    ∃ y : σ → R, (∀ s, a ∣ y s - x s) ∧ (∀ s, s ∉ Set.range e → y s = x s) ∧
      (∀ i, a ^ 2 ∣ aeval y (F i)) := by
  classical
  let J := Matrix.of fun i j => aeval x (pderiv (e j) (F i))
  have hsurj : Function.Surjective J.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    rwa [aeval_minor] at hJ
  choose r hr using hF
  obtain ⟨v, hv⟩ := hsurj (-r)
  refine ⟨fun s => x s + a * (∑ j, if s = e j then v j else 0), ?_, ?_, ?_⟩
  · intro s
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · intro s hs
    have hne : ∀ j, s ≠ e j := fun j hj => hs ⟨j, hj.symm⟩
    simp [hne]
  · intro i
    obtain ⟨b, hb⟩ := taylor e x v a (F i)
    have hvi : (∑ j, aeval x (pderiv (e j) (F i)) * v j) = -r i :=
      congrFun hv i
    exact ⟨b, by rw [hb, hr, hvi, mul_neg, add_neg_cancel, zero_add]⟩

variable {p : ℕ} [Fact p.Prime]

/-- Reduction of an integral polynomial evaluated at a lift of `z`. -/
theorem reduce_aeval {x : σ → ℤ_[p]} {z : σ → ZMod p}
    (hx : ∀ s, PadicInt.toZMod (x s) = z s) (f : MvPolynomial σ ℤ) :
    PadicInt.toZMod (aeval x f) = aeval z f := by
  rw [aeval_def, hom_eval₂,
    RingHom.ext_int (PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p])) (algebraMap ℤ (ZMod p)),
    show (fun i => PadicInt.toZMod (x i)) = z from funext hx, aeval_def]

theorem isUnit_aeval {x : σ → ℤ_[p]} {z : σ → ZMod p}
    (hx : ∀ s, PadicInt.toZMod (x s) = z s) {f : MvPolynomial σ ℤ}
    (hf : aeval z f ≠ 0) : IsUnit (aeval x f) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
  exact fun h => hf ((reduce_aeval hx f).symm.trans (RingHom.mem_ker.mp h))

private theorem dvd_iff_reduce (a : ℤ_[p]) :
    (p : ℤ_[p]) ∣ a ↔ PadicInt.toZMod a = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem isClosed_dvd {X : Type*} [TopologicalSpace X] {f : X → ℤ_[p]}
    (hf : Continuous f) (n : ℕ) : IsClosed {x | (p : ℤ_[p]) ^ n ∣ f x} := by
  simp_rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact isClosed_le hf.norm continuous_const

/-- The approximants keep a prescribed residue and a prescribed value on every
unselected coordinate. Precision starts at one, since the Jacobian is controlled
on the residue class. -/
private def approx (F : ι → MvPolynomial σ ℤ) (e : ι → σ) (c : σ → ℤ_[p])
    (n : ℕ) : Set (σ → ℤ_[p]) :=
  {x | (∀ s, (p : ℤ_[p]) ∣ x s - c s) ∧ (∀ s, s ∉ Set.range e → x s = c s) ∧
      (∀ i, (p : ℤ_[p]) ^ (n + 1) ∣ aeval x (F i))}

omit [Fintype ι] [DecidableEq ι] in
private theorem approx_closed (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (c : σ → ℤ_[p]) (n : ℕ) : IsClosed (approx F e c n) := by
  rw [approx, Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun s => ?_
    simpa only [pow_one, Pi.sub_apply] using
      isClosed_dvd (p := p) ((continuous_apply (A := fun _ : σ => ℤ_[p]) s).sub
        (continuous_const (y := c s))) 1
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun s => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply s) continuous_const
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_dvd ?_ _
    simp_rw [aeval_def, eval₂_eq_eval_map]
    exact continuous_eval _

private theorem residue_of_dvd {x c : σ → ℤ_[p]} {z : σ → ZMod p}
    (hc : ∀ s, PadicInt.toZMod (c s) = z s) (hx : ∀ s, (p : ℤ_[p]) ∣ x s - c s) :
    ∀ s, PadicInt.toZMod (x s) = z s := by
  intro s
  rw [← hc, ← sub_eq_zero, ← map_sub, ← dvd_iff_reduce]
  exact hx s

private theorem approx_nonempty (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (z : σ → ZMod p) (c : σ → ℤ_[p]) (hc : ∀ s, PadicInt.toZMod (c s) = z s)
    (hF : ∀ i, aeval z (F i) = 0) (hJ : aeval z (minor F e) ≠ 0) (n : ℕ) :
    (approx F e c n).Nonempty := by
  induction n with
  | zero =>
    refine ⟨c, fun s => by simp, fun _ _ => rfl, fun i => ?_⟩
    rw [zero_add, pow_one, dvd_iff_reduce, reduce_aeval hc, hF]
  | succ n ih =>
    obtain ⟨x, hx, hfixed, hroot⟩ := ih
    have hunit := isUnit_aeval (residue_of_dvd hc hx) hJ
    obtain ⟨y, hy, hsame, hprec⟩ := newton F e x _ hroot hunit
    refine ⟨y, ?_, fun s hs => (hsame s hs).trans (hfixed s hs), ?_⟩
    · intro s
      have hpow : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (n + 1) := by
        rw [pow_succ]
        exact dvd_mul_left _ _
      simpa only [sub_add_sub_cancel] using dvd_add (hpow.trans (hy s)) (hx s)
    · intro i
      refine Dvd.dvd.trans ?_ (hprec i)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)

/-- Smooth lifting with prescribed frozen coordinates. No injectivity condition
on `e` is needed since a repeated column would force the determinant to vanish. -/
theorem exists_lift_at (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (z : σ → ZMod p) (c : σ → ℤ_[p]) (hc : ∀ s, PadicInt.toZMod (c s) = z s)
    (hF : ∀ i, aeval z (F i) = 0) (hJ : aeval z (minor F e) ≠ 0) :
    ∃ x : σ → ℤ_[p], (∀ s, PadicInt.toZMod (x s) = z s) ∧
      (∀ s, s ∉ Set.range e → x s = c s) ∧
      (∀ i, aeval x (F i) = 0) ∧ IsUnit (aeval x (minor F e)) := by
  have hdecr : ∀ n, approx F e c (n + 1) ⊆ approx F e c n := by
    rintro n x ⟨hx, hfixed, hroot⟩
    exact ⟨hx, hfixed, fun i => (pow_dvd_pow _ (Nat.le_succ _)).trans (hroot i)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (approx F e c) hdecr (approx_nonempty F e z c hc hF hJ)
    (approx_closed F e c 0).isCompact (approx_closed F e c)
  have hall := Set.mem_iInter.mp hx
  have hres := residue_of_dvd hc (hall 0).1
  refine ⟨x, hres, (hall 0).2.1, fun i => ?_, isUnit_aeval hres hJ⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (Nat.le_succ n)).trans ((hall n).2.2 i)

/-- A smooth residue point lifts to a p-adic point with unit Jacobian minor.
Unselected coordinates stay at the least nonnegative representatives. -/
theorem exists_lift (F : ι → MvPolynomial σ ℤ) (e : ι → σ)
    (z : σ → ZMod p) (hF : ∀ i, aeval z (F i) = 0) (hJ : aeval z (minor F e) ≠ 0) :
    ∃ x : σ → ℤ_[p], (∀ s, PadicInt.toZMod (x s) = z s) ∧
      (∀ s, s ∉ Set.range e → x s = ((z s).val : ℤ_[p])) ∧
      (∀ i, aeval x (F i) = 0) ∧ IsUnit (aeval x (minor F e)) :=
  exists_lift_at F e z (fun s => (z s).val)
    (fun s => by rw [map_natCast, ZMod.natCast_zmod_val]) hF hJ

end Turns.Lift
