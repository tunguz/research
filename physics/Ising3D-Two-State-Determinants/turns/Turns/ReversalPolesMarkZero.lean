import Turns.ReversalStraightMarkRows

/-! # Constant terms of the marked chart before active contraction

The geometric truncation for an active phase need not satisfy an exact
inverse law. We retain its error rather than setting it to zero in the
coefficient ring.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection.Origin
open Finset Tensor

variable {K R : Type*} [CommRing K] [CommRing R]

def factor0 (d : Data K) (i : Fin 3) := if d.active i then d.v i * d.u i else 1
def initial (d : Data K) := factor0 d 0 * factor0 d 1 * factor0 d 2

theorem C_mul (a b : K) : C (a*b) = C a * C b := by
  simp only [C,AddMonoidAlgebra.single_mul_single,zero_add]

theorem C_sub (a b : K) : C (a-b) = C a - C b :=
  map_sub (AddMonoidAlgebra.singleZeroRingHom (R:=K) (M:=Deg)) a b

theorem C_one : C (1 : K) = (1 : Rep K) := rfl

variable (φ : Rep K →+* R) (d : Data K) {n : ℕ} (hn : 0 < n)
    (h : ∀ i, φ (param i) = 0)

include hn in
theorem geo_zero {u : Rep K} (hu : φ u = 0) : φ (geo n u) = 1 := by
  rw [geo,map_sum,sum_eq_single 0]
  · rw [pow_zero,map_one]
  · intro i _ hi
    rw [map_pow,hu,zero_pow hi]
  · exact fun ho => False.elim (ho (mem_range.mpr hn))

include hn h in
theorem h_zero (i : Fin 3) : φ (d.hTerm n i) = φ (C (factor0 d i)) := by
  have hv : φ (d.actStep i) = 0 := by
    simp [Data.actStep,Data.state,h]
  rw [Data.hTerm,map_mul,Data.normal,factor0]
  by_cases ha : d.active i = true
  · rw [ite_eq_left ha,ite_eq_left ha,ite_eq_left ha,geo_zero φ hn hv,d.eval_H]
    simp [H,Data.evalState,Data.evalSite,Data.site,Data.state,ha,h,C_mul]
  · rw [ite_eq_right ha,ite_eq_right ha,ite_eq_right ha,C_one]
    simp only [Data.state,map_add,map_mul,h,zero_mul,mul_zero,add_zero]
    rw [← map_mul,axis_cancel]

include h in
theorem u_zero (n : ℕ) (i : Fin 3) : φ (d.uTerm n i) = 0 := by
  rw [Data.uTerm,map_mul]
  suffices φ (if d.active i then Tensor.U d.state (d.site n i) else
      d.state.B*(tau-axis i 1)+param 2*C d.x+
      d.state.ρ*(d.state.q-d.state.ρ*d.state.E)*d.excessK n i) = 0 by
    rw [this,zero_mul]
  by_cases ha : d.active i = true
  · rw [ite_eq_left ha,d.eval_U]
    simp [Tensor.U,Data.evalState,Data.evalSite,Data.site,Data.state,ha,h]
  · rw [ite_eq_right ha]
    simp [Data.state,h]

include h in
theorem pair_zero (n : ℕ) (i j : Fin 3) : φ (d.pairTerm n i j) = 0 := by
  rw [Data.pairTerm,map_mul,map_mul,d.eval_cross]
  simp [cross,Data.evalState,Data.state,h]

include h hn in
theorem determinant : φ (d.determinant n) = φ (C (initial d)) := by
  simp only [Data.determinant,tri,map_add,map_mul,map_sub,h_zero φ d hn h,
    u_zero φ d h,pair_zero φ d h,mul_zero,zero_mul,sub_zero,add_zero,initial,C_mul]

end Turns.Reversal.Straight.Mark.Projection.Origin
