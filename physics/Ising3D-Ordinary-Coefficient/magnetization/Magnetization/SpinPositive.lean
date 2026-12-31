import Magnetization.SpinGraph
import Ising.Shared.Lattice.Graphs.GraphGriffiths

/-!
# Positivity for a fixed set of active bonds

An active edge has factor `exp (K σᵢ σⱼ) - 1`. Its two spin coefficients
`cosh K - 1` and `sinh K` are nonnegative. We keep track of every spin
moment when adjoining factors. This also lets us retain the linear term
in the external field and discard the higher terms after summing over spins.
-/

namespace Magnetization.SpinGraph
open Ising3D Finset

variable {V : Type} [DecidableEq V]

private def PositiveMoments (A : Finset V) (w : Finset V → ℝ) : Prop :=
  ∀ T : Finset V, 0 ≤ ∑ s ∈ A.powerset, (∏ t ∈ T, spin s t) * w s

private theorem base_moments (A : Finset V) : PositiveMoments A (fun _ => 1) := by
  intro T
  let m (v : V) : ℕ := if v ∈ T then 1 else 0
  have hm (s : Finset V) (hs : s ∈ A.powerset) :
      (∏ t ∈ T, spin s t) * 1 = ∏ v ∈ A, spin s v ^ m v := by
    simp only [mul_one, m, pow_ite, pow_one, pow_zero, prod_ite_mem]
    rw [inter_comm]
    refine (prod_subset inter_subset_left ?_).symm
    intro v hv h
    have hv' : v ∉ s := fun hvs => h (mem_inter.mpr ⟨hv, mem_powerset.mp hs hvs⟩)
    simp [spin, hv']
  rw [sum_congr rfl hm, sum_powerset_prod_spin_pow_aux]
  split <;> positivity

variable {A : Finset V} {w : Finset V → ℝ}

private theorem PositiveMoments.total (hw : PositiveMoments A w) :
    0 ≤ ∑ s ∈ A.powerset, w s := by
  simpa using hw ∅

private theorem PositiveMoments.mark (hw : PositiveMoments A w) (i : V) :
    PositiveMoments A (fun s => spin s i * w s) := by
  intro T
  have hs (s : Finset V) := prod_spin_mul_prod_spin s T {i}
  simp only [prod_singleton] at hs
  simp only [← mul_assoc, hs]
  exact hw _

private theorem exp_of_sign {u : ℝ} (hu : u * u = 1) (k : ℝ) :
    Real.exp (k * u) = Real.cosh k + Real.sinh k * u := by
  rcases mul_self_eq_one_iff.mp hu with rfl | rfl
  · simp [Real.cosh_add_sinh]
  · simp [← sub_eq_add_neg, Real.cosh_sub_sinh]

private theorem PositiveMoments.factor (hw : PositiveMoments A w)
    (u : Finset V → ℝ) (hs : ∀ s, u s * u s = 1)
    (hu : PositiveMoments A (fun s => u s * w s)) {k c : ℝ}
    (hk : 0 ≤ k) (hc : c ≤ 1) :
    PositiveMoments A (fun s => (Real.exp (k * u s) - c) * w s) := by
  intro T
  have h := add_nonneg
    (mul_nonneg (sub_nonneg.mpr (hc.trans (Real.one_le_cosh k))) (hw T))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hk) (hu T))
  rw [mul_sum, mul_sum, ← sum_add_distrib] at h
  refine h.trans (le_of_eq (sum_congr rfl fun s _ => ?_))
  dsimp only
  rw [exp_of_sign (hs s)]
  ring

private theorem active_moments {K : ℝ} (hK : 0 ≤ K) (A : Finset V) (F : Finset (V × V)) :
    PositiveMoments A (fun s => active K s F) := by
  induction F using Finset.induction_on with
  | empty => simpa [active] using base_moments A
  | insert e F he ih =>
    have hp (s : Finset V) : pair s e * pair s e = 1 := by
      rw [pair, mul_mul_mul_comm, infra_spin_mul_self, infra_spin_mul_self, one_mul]
    have hm : PositiveMoments A (fun s => pair s e * active K s F) := by
      simpa only [pair, mul_assoc] using (ih.mark e.2).mark e.1
    simpa only [active, prod_insert he] using
      ih.factor (fun s => pair s e) hp hm hK (le_refl (1 : ℝ))

/-- The two-source weight is nonnegative for each connected vertex set. -/
theorem link_nn (E : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K) (A : Finset V) (i j : V) :
    0 ≤ link E K A i j := by
  refine sum_nonneg fun F _ => ?_
  simpa only [mul_assoc] using (((active_moments hK A F).mark j).mark i).total

/-- The weight of the disagreement component at the ghost is nonnegative. -/
theorem ghost_nn (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) :
    0 ≤ ghost E K h A := by
  have hB (B : Finset V) (F : Finset (V × V)) :
      PositiveMoments A (fun s => (∏ i ∈ B, (Real.exp (2 * h * spin s i) - 1)) *
        active (2*K) s F) := by
    induction B using Finset.induction_on with
    | empty => simpa using active_moments (show 0 ≤ 2 * K by positivity) A F
    | insert i B hi ih =>
      simpa only [prod_insert hi, mul_assoc] using
        ih.factor (fun s => spin s i) (fun s => infra_spin_mul_self s i)
          (ih.mark i) (show 0 ≤ 2 * h by positivity) (le_refl (1 : ℝ))
  exact sum_nonneg fun B _ => sum_nonneg fun F _ => (hB B F).total

private theorem PositiveMoments.single_lower (hw : PositiveMoments A w)
    {h : ℝ} (hh : 0 ≤ h) (i : V) :
    (∑ s ∈ A.powerset, w s) + h * (∑ s ∈ A.powerset, spin s i * w s) ≤
      ∑ s ∈ A.powerset, Real.exp (h * spin s i) * w s := by
  have heq (s : Finset V) : Real.exp (h * spin s i) * w s =
      Real.cosh h * w s + Real.sinh h * (spin s i * w s) := by
    rw [exp_of_sign (infra_spin_mul_self s i), add_mul, mul_assoc]
  simp_rw [heq, sum_add_distrib, ← mul_sum]
  exact add_le_add (le_mul_of_one_le_left hw.total (Real.one_le_cosh h))
    (mul_le_mul_of_nonneg_right (Real.self_le_sinh_iff.mpr hh) (hw.mark i).total)

private theorem PositiveMoments.fields_lower (hw : PositiveMoments A w)
    {h : ℝ} (hh : 0 ≤ h) (B : Finset V) :
    (∑ s ∈ A.powerset, w s) + h * (∑ j ∈ B, ∑ s ∈ A.powerset, spin s j * w s) ≤
      ∑ s ∈ A.powerset, w s * Real.exp (h * ∑ j ∈ B, spin s j) := by
  induction B using Finset.induction_on generalizing w with
  | empty => simp
  | insert i B hi ih =>
    let v (s : Finset V) := Real.exp (h * spin s i) * w s
    have hv : PositiveMoments A v := by
      simpa only [v, sub_zero] using hw.factor (fun s => spin s i)
        (fun s => infra_spin_mul_self s i) (hw.mark i) hh zero_le_one
    have hj (j : V) : (∑ s ∈ A.powerset, spin s j * w s) ≤
        ∑ s ∈ A.powerset, spin s j * v s := by
      refine le_trans (le_add_of_nonneg_right
        (mul_nonneg hh ((hw.mark j).mark i).total)) ?_
      simpa only [v, mul_left_comm (Real.exp _)] using (hw.mark j).single_lower hh i
    simp_rw [sum_insert hi, mul_add, Real.exp_add]
    rw [← add_assoc]
    refine (add_le_add (hw.single_lower hh i)
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hj j)) hh)).trans ?_
    refine (ih hv).trans_eq (sum_congr rfl fun s _ => ?_)
    dsimp only [v]
    ring

/-- The single field insertion in the active cluster gives a lower bound
for the full field weight after summing over the spin configurations. -/
theorem active_mass {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i : V)
    (F : Finset (V × V)) :
    h * (∑ j ∈ A, ∑ s ∈ A.powerset, spin s i * spin s j * active K s F) ≤
      ∑ s ∈ A.powerset, spin s i * active K s F * Real.exp (h * ∑ j ∈ A, spin s j) := by
  have hw := (active_moments hK A F).mark i
  have hle := (le_add_of_nonneg_left hw.total).trans (hw.fields_lower hh A)
  refine le_trans (le_of_eq ?_) hle
  exact congrArg (h * ·) (sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring)

end Magnetization.SpinGraph
