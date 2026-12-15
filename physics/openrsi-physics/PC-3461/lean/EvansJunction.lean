import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kerr–AdS₅ radial matching at y = 1

The dimensionless frequency here is w = σ/Ω_H. Matrix conventions agree with
research/exterior/kerr_evans/reduce.py. The three matrices are explicit polynomial
data. Their geometric derivation from the metric is separate from these identities.
-/

open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace PC3461.Evans.Junction

abbrev Five := Fin 5
abbrev Ten := Fin 10
private abbrev Sq := Matrix Five Five ℝ

/-- Five infinitesimal displacements to the twenty radial-gauge jet components.
The first ten rows are Q and the last ten are dQ/du. -/
def gauge (w : ℝ) : Matrix (Fin 20) Five ℝ :=
  !![-4068120/2725801, -52080*w/31369, 0, 0, 0;
     2352/1651, 19*w/12, 1651*w/300, 0, 0;
     0, -10850/31369, 0, 3*w/5, 0;
     0, 0, 0, 0, 3*w/5;
     -211/1728, 0, 0, 0, 0;
     0, 95/144, 1651/720, 0, -1651/1440;
     0, 0, 0, 1651/1440, 0;
     5/48, 0, 0, -3/2, 0;
     0, 0, 0, 1/2, 0;
     0, 0, 0, 0, 1/2;
     200987207225/2650675198639 - 72*w^2/155, -970900*w/2725801, 0, 0, 0;
     -59118010/84499831, -35*w/144, -20867*w/3600, 0, 0;
     -6*w/31, -14292600/51790219, 0, -7*w/20, 0;
     0, 0, 0, 0, -7*w/20;
     505691/1285632, 0, 0, 0, 0;
     0, 245/864, -931/864, 0, 931/1728;
     -1651/8928, 0, 0, -931/1728, 0;
     3445/11904, 0, 0, 0, 0;
     -5/62, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- Four Codazzi rows and one Hamiltonian row on dQ/du, at Q = 0. -/
def constraints (w : ℝ) : Matrix Five Ten ℝ :=
  !![0, 361*w/3472, 5/4, 0, 90*w/1651, 1425/1651, 0, w, 0, 0;
     0, 31369*w/86800, 0, 0, 0, 3, 0, 0, 0, 0;
     31369/17360, 0, -94107*w/21700, 0, -1080/1651, 0, -3, -6, -12, 0;
     0, 31369*w/347200, 0, -282321*w/86800, 0, 3, 0, 0, 0, -9;
     -58729/499968, 9576/51181, 0, 0, 12120105/84499831, 0, 0, 67/31, 0, 0]

/-- Four divergence rows and one trace row at conformal infinity. -/
def tt (w : ℝ) : Matrix Five Ten ℝ :=
  !![19*w/112, 0, 3, 0, 0, 0, 0, 0, 0, 0;
     0, 19*w/112, 0, 0, 0, 3, 0, 0, 0, 0;
     0, 0, -57*w/28, 0, 0, 0, -3, 6, -12, 0;
     0, 19*w/448, 0, -171*w/112, 0, 3, 0, 0, 0, -9;
     19/112, 0, 0, 0, -1/8, 0, 0, -1, 0, 0]

def gaugeRows : Five → Fin 20 := ![0, 2, 5, 6, 9]
def drop : Five → Ten := ![0, 1, 2, 5, 9]
def keep : Five → Ten := ![3, 4, 6, 7, 8]
def ttPivot : Five → Ten := ![0, 2, 5, 8, 9]
def ttFree : Five → Ten := ![1, 3, 4, 6, 7]

private def three (A : Sq) (i j k : Five) : ℝ :=
  A 2 i * A 3 j * A 4 k - A 2 i * A 3 k * A 4 j
    - A 2 j * A 3 i * A 4 k + A 2 j * A 3 k * A 4 i
    + A 2 k * A 3 i * A 4 j - A 2 k * A 3 j * A 4 i

private def four (A : Sq) (i j k l : Five) : ℝ :=
  (-1)^0 * A 1 i * three A j k l + (-1)^1 * A 1 j * three A i k l
    + (-1)^2 * A 1 k * three A i j l + (-1)^3 * A 1 l * three A i j k

private theorem five (A : Sq) :
    A.det = (-1)^0 * A 0 0 * four A 1 2 3 4 + (-1)^1 * A 0 1 * four A 0 2 3 4
      + (-1)^2 * A 0 2 * four A 0 1 3 4 + (-1)^3 * A 0 3 * four A 0 1 2 4
      + (-1)^4 * A 0 4 * four A 0 1 2 3 := by
  rw [det_succ_row_zero, Fin.sum_univ_five]
  simp only [det_succ_row_zero (n:=3), Fin.sum_univ_four, det_fin_three]
  rfl

theorem gauge_det (w : ℝ) :
    ((gauge w).submatrix gaugeRows id).det = 36782585/54205632 := by
  rw [five]
  norm_num [four, three, gaugeRows, gauge]

theorem constraints_det (w : ℝ) :
    ((constraints w).submatrix id drop).det = 87723/7688 := by
  rw [five]
  norm_num [four, three, drop, constraints]
  ring

theorem tt_det (w : ℝ) :
    ((tt w).submatrix id ttPivot).det = 4617/28 := by
  rw [five]
  norm_num [four, three, ttPivot, tt]

theorem gauge_injective (w : ℝ) : Function.Injective (gauge w).mulVec := by
  have h : ((gauge w).submatrix gaugeRows id).det ≠ 0 := by
    rw [gauge_det]
    norm_num
  intro u v huv
  apply Matrix.mulVec_injective_of_det_ne_zero h
  funext i
  exact congrFun huv (gaugeRows i)

theorem gauge_continuous (i : Fin 20) (j : Fin 5) :
    Continuous (fun w : ℝ ↦ gauge w i j) := by
  fin_cases i <;> fin_cases j <;> simp [gauge] <;> fun_prop

private theorem sum_drop (x : Ten → ℝ) :
    (∑ i, x i) = (∑ i, x (drop i)) + (∑ i, x (keep i)) := by
  simp [Ten, Five, Fin.sum_univ_succ, drop, keep]
  ring

private theorem sum_tt (x : Ten → ℝ) :
    (∑ i, x i) = (∑ i, x (ttPivot i)) + (∑ i, x (ttFree i)) := by
  simp [Ten, Five, Fin.sum_univ_succ, ttPivot, ttFree]
  ring

private theorem kernel_of_minor (A : Matrix Five Ten ℝ)
    (p f : Five → Ten)
    (hpart : ∀ x : Ten → ℝ, (∑ i, x i) = (∑ i, x (p i)) + (∑ i, x (f i)))
    (hd : (A.submatrix id p).det ≠ 0)
    (v : Ten → ℝ) (h : A.mulVec v = 0) (hf : ∀ i, v (f i) = 0) : v = 0 := by
  have hp : (fun i ↦ v (p i)) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    rw [mulVec_zero]
    funext i
    have he := congrFun h i
    change (∑ j, A i j * v j) = 0 at he
    rw [hpart] at he
    simp only [hf, mul_zero, Finset.sum_const_zero, add_zero] at he
    exact he
  have hp' (i : Five) : v (p i) = 0 := congrFun hp i
  funext i
  have he := hpart (fun j ↦ if j = i then v j else 0)
  simpa [hp', hf] using he

/-- The five retained derivative entries determine all ten when the difference
of the metric entries is zero and the five homogeneous constraints hold. -/
theorem recover (w : ℝ) (v : Fin 10 → ℝ)
    (h : (constraints w).mulVec v = 0) (hk : ∀ i : Fin 5, v (keep i) = 0) : v = 0 :=
  kernel_of_minor (constraints w) drop keep sum_drop
    (by rw [constraints_det]; norm_num) v h hk

theorem tt_recover (w : ℝ) (v : Fin 10 → ℝ)
    (h : (tt w).mulVec v = 0) (hk : ∀ i : Fin 5, v (ttFree i) = 0) : v = 0 :=
  kernel_of_minor (tt w) ttPivot ttFree sum_tt
    (by rw [tt_det]; norm_num) v h hk

/-- The normalizable TT leading data in terms of the five freely prescribed components. -/
def ttLift (w : ℝ) (v : Five → ℝ) : Ten → ℝ :=
  ![14/19 * v 2 + 112/19 * v 4, v 0,
    -w/24 * v 2 - w/3 * v 4, v 1, v 2, -19*w/336 * v 0, v 3, v 4,
    19*w^2/2688 * v 2 - v 3/4 + (19*w^2/336 + 1/2) * v 4,
    -19*w/1344 * v 0 - 19*w/112 * v 1]

theorem tt_lift_solves (w : ℝ) (v : Five → ℝ) : (tt w).mulVec (ttLift w v) = 0 := by
  funext i
  fin_cases i <;> simp [tt, ttLift, mulVec, dotProduct, Ten, Fin.sum_univ_succ] <;> ring

theorem tt_lift_free (w : ℝ) (v : Five → ℝ) (i : Five) : ttLift w v (ttFree i) = v i := by
  fin_cases i <;> rfl

theorem tt_lift_unique (w : ℝ) (v : Five → ℝ) :
    ∃! q : Ten → ℝ, (tt w).mulVec q = 0 ∧ ∀ i, q (ttFree i) = v i := by
  refine ⟨ttLift w v, ⟨tt_lift_solves w v, tt_lift_free w v⟩, ?_⟩
  rintro q ⟨hq, he⟩
  apply sub_eq_zero.mp
  apply tt_recover w
  · rw [mulVec_sub, hq, tt_lift_solves, sub_zero]
  · intro i
    rw [Pi.sub_apply, he, tt_lift_free, sub_self]

theorem tt_lift_continuous (v : Five → ℝ) (i : Ten) :
    Continuous (fun w : ℝ ↦ ttLift w v i) := by
  fin_cases i <;> simp [ttLift] <;> fun_prop

#print axioms gauge_det
#print axioms constraints_det
#print axioms tt_det
#print axioms gauge_injective
#print axioms gauge_continuous
#print axioms recover
#print axioms tt_recover
#print axioms tt_lift_solves
#print axioms tt_lift_free
#print axioms tt_lift_unique
#print axioms tt_lift_continuous

end PC3461.Evans.Junction
end
