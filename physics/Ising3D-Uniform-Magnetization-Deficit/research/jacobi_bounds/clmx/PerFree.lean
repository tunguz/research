import PerWindow
import PerSeam
import Mathlib.Tactic.FinCases

/-!
# The free-cube definition of bulk pressure

Cut the three periodic seams, one bond for each site of a positive face.
The resulting bound on the pressure difference tends to zero for any
fixed external field.
-/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit IsingI Filter
open scoped Topology

/-- The pressure per site with no couplings to the exterior of the cube. -/
def freePressure (h : ℝ) (r : ℕ) : ℝ :=
  Real.log (DSS.part (Wall.J (box r)) (fun _ => h)) / ((box r).card : ℝ)

private def wrap (r : ℕ) : ↥(box r) ≃ T (2*r+1) :=
  Equiv.ofBijective (fun x : ↥(box r) => embed (2*r+1) 0 x.val) (by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_coe, card_T]
    refine ⟨fun x y h => Subtype.ext (embed_injOn (r := r) 0 (by omega)
      x.property y.property h), ?_⟩
    exact_mod_cast box_card_cast r)

private theorem face_card (r : ℕ) (i : Fin 3) :
    ((box r).filter fun x => x i = (r : ℤ)).card = (2*r+1)^2 := by
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hc : I.card = 2*r+1 := by rw [show I = _ from rfl, Int.card_Icc]; omega
  have e : ((box r).filter fun x => x i = (r : ℤ)) =
      Fintype.piFinset (fun j : Fin 3 => if i = j then {(r : ℤ)} else I) := by
    ext x
    simp only [Finset.mem_filter, box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, e⟩ j
      split
      · subst j; exact Finset.mem_singleton.mpr e
      · exact hx j
    · intro h
      have hx : x i = (r : ℤ) := by simpa using h i
      refine ⟨fun j => ?_, hx⟩
      by_cases hj : i = j
      · subst j; simp [hx]
      · simpa [hj, I] using h j
  rw [e, Fintype.card_piFinset]
  fin_cases i <;> simp [Fin.prod_univ_succ, hc, sq]

private theorem step_mem_iff (r : ℕ) (x : ↥(box r)) (i : Fin 3) :
    x.val + Pi.single i 1 ∈ box r ↔ x.val i ≠ (r : ℤ) := by
  have hx := x.property
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  constructor
  · intro h
    have hi := h i
    simp only [Pi.add_apply, Pi.single_eq_same] at hi
    omega
  · intro hi j
    have := hx j
    simp only [Pi.add_apply, Pi.single_apply]
    split
    · subst j; omega
    · omega

private theorem one_edge (r : ℕ) (x : ↥(box r)) (i : Fin 3) :
    (∑ y : ↥(box r), ((if wrap r y = wrap r x + Pi.single i 1 then criticalBeta else 0) -
      (if y.val = x.val + Pi.single i 1 then criticalBeta else 0))) =
    (if x.val i = (r : ℤ) then criticalBeta else 0) := by
  by_cases h : x.val i = (r : ℤ)
  · have hno : ∀ y : ↥(box r), y.val ≠ x.val + Pi.single i 1 := by
      intro y hy
      have hy' := y.property
      rw [hy, step_mem_iff] at hy'
      exact hy' h
    simp only [hno, ↓reduceIte, sub_zero, h]
    exact ((wrap r).sum_comp (fun t => if t = wrap r x + Pi.single i 1 then criticalBeta else 0)).trans
      (Fintype.sum_ite_eq' _ (fun _ => criticalBeta))
  · rw [ite_eq_right h]
    let z : ↥(box r) := ⟨_, (step_mem_iff r x i).mpr h⟩
    have ez : wrap r z = wrap r x + Pi.single i 1 :=
      embed_step (n := 2*r+1) 0 x.val i
    refine Finset.sum_eq_zero fun y _ => ?_
    have he : wrap r y = wrap r x + Pi.single i 1 ↔ y.val = x.val + Pi.single i 1 := by
      rw [← ez, Equiv.apply_eq_iff_eq, ← Subtype.val_inj]
    simp only [he, sub_self]

private theorem seam_weight (r : ℕ) :
    (∑ x, ∑ y, |Wall.J (box r) x y - J (2*r+1) (wrap r x) (wrap r y)|) =
      3 * criticalBeta * (2*(r : ℝ)+1)^2 := by
  have le (x y : ↥(box r)) : Wall.J (box r) x y ≤ J (2*r+1) (wrap r x) (wrap r y) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : y.val = x.val + Pi.single i 1
    · have hw : wrap r y = wrap r x + Pi.single i 1 := by
        change embed (2*r+1) 0 y.val = embed (2*r+1) 0 x.val + Pi.single i 1
        rw [h, embed_step]
      rw [ite_eq_left h, ite_eq_left hw]
    · rw [ite_eq_right h]
      exact ite_nonneg criticalBeta_nonneg le_rfl
  have row (x : ↥(box r)) :
      (∑ y, |Wall.J (box r) x y - J (2*r+1) (wrap r x) (wrap r y)|) =
        ∑ i : Fin 3, if x.val i = (r : ℤ) then criticalBeta else 0 := by
    simp_rw [abs_sub_comm (Wall.J (box r) x _), abs_of_nonneg (sub_nonneg.mpr (le x _))]
    unfold J Wall.J
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => one_edge r x i
  simp_rw [row]
  rw [Finset.sum_comm]
  have face (i : Fin 3) :
      (∑ x : ↥(box r), if x.val i = (r : ℤ) then criticalBeta else 0) =
      ((2*(r : ℝ)+1)^2) * criticalBeta := by
    rw [Finset.sum_coe_sort (box r) (fun x => if x i = (r : ℤ) then criticalBeta else 0),
      ← Finset.sum_filter, Finset.sum_const, face_card, nsmul_eq_mul]
    push_cast
    rfl
  simp_rw [face]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Cutting seams costs at most three missing positive faces, uniformly
in the external field. -/
theorem free_difference (h : ℝ) (r : ℕ) :
    |freePressure h r - pressure h (2*r+1)| ≤ 3 * criticalBeta / (2*(r : ℝ)+1) := by
  have hdiff := log_part_diff (wrap r) (Wall.J (box r)) (J (2*r+1)) h
  rw [seam_weight] at hdiff
  rw [freePressure, pressure, dite_eq_right (by omega)]
  change |Real.log (DSS.part (Wall.J (box r)) (fun _ => h)) / ((box r).card : ℝ) -
    Real.log (DSS.part (J (2*r+1)) (fun _ => h)) / ((↑(2*r+1 : ℕ) : ℝ)^3)| ≤ _
  rw [box_card_cast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ← sub_div, abs_div, abs_of_pos (show 0 < (2*(r : ℝ)+1)^3 by positivity)]
  refine (div_le_div_of_nonneg_right hdiff (by positivity)).trans_eq ?_
  field_simp

/-- The infinite-volume pressure obtained from periodic cubes is also
the limit of the pressure with free boundary conditions. -/
theorem free_limit {h p : ℝ} (hp : Tendsto (pressure h) atTop (𝓝 p)) :
    Tendsto (freePressure h) atTop (𝓝 p) := by
  have hside : Tendsto (fun r : ℕ => 2*r+1) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop k] with r hr using by omega
  have hz : Tendsto (fun r : ℕ => 3 * criticalBeta / (2*(r : ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hside).const_div_atTop (3 * criticalBeta)
  have hl := (hp.comp hside).sub hz
  have hu := (hp.comp hside).add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun r => ?_) (fun r => ?_)
  · change pressure h (2*r+1) - 3 * criticalBeta / (2*(r : ℝ)+1) ≤ freePressure h r
    linarith only [(abs_le.mp (free_difference h r)).1]
  · exact sub_le_iff_le_add'.mp (abs_le.mp (free_difference h r)).2

end Ising3D.Per
