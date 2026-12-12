import LensRods

/- Realizing the two nontrivial angular maps in the adapted basis.
One map works both at the single-spin boundary (without exchanging
axes) and for a reversed profile (with the axes exchanged). -/
open Set Matrix BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.LensMaps
open LensAxes LensRods

variable {d e : OrbitData} {x : ℝ} {u v : V} {swap : Bool}
local notation "I" => Icc (-1:ℝ) 1

private theorem negative (h : RegularAxis (-1) 1 x d v) :
    RegularAxis (-1) 1 x d (-v) := by
  have eq : d.axisNormSquared (-v) = d.axisNormSquared v := by
    funext t
    simp [OrbitData.axisNormSquared]
    ring
  refine ⟨h.positive_trace, by rw [Matrix.mulVec_neg,h.collapses,neg_zero], ?_⟩
  rw [eq]
  exact h.no_conical_defect

theorem of_single (h : RegularSphericalData (-1) 1 d) (hz : d.g11 1 = 0) :
    ∃ u v, Single d u v := by
  obtain ⟨p,q,hp,hq,nd⟩ := h.independent_axes
  have hy := h.determinant_zero.2
  unfold OrbitData.determinant at hy
  rw [hz, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hy
  have ht := hq.positive_trace
  rw [hz,zero_add] at ht
  have hn := congrFun hq.collapses 1
  simp [OrbitData.gram,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,hy,ht.ne'] at hn
  have hq0 : q 0 ≠ 0 := by
    intro h0
    exact nd (by simp [h0,hn])
  rcases hq0.lt_or_gt with lt|gt
  · exact ⟨p,-q,hp,negative hq,by simp [hn],neg_pos.mpr lt⟩
  · exact ⟨p,q,hp,hq,hn,gt⟩

def turn : V ≃ₗ[ℝ] V where
  toFun w := ![w 0,-w 1]
  invFun w := ![w 0,-w 1]
  left_inv w := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' w z := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a w := by ext i; fin_cases i <;> simp

theorem reversed (hp : ∀ x ∈ I, d.g11 x = e.g11 (orient swap x))
    (hy : ∀ x ∈ I, d.g12 x = -e.g12 (orient swap x))
    (hz : ∀ x ∈ I, d.g22 x = e.g22 (orient swap x)) : Match d e swap turn := by
  constructor
  · intro t ht u v
    simp [pair, OrbitData.gram, Matrix.mulVec_apply_eq_sum, dotProduct, Fin.sum_univ_two,
      turn,hp t ht,hy t ht,hz t ht]
    ring
  · intro t ht
    simp [OrbitData.determinant,hp t ht,hy t ht,hz t ht]
  · ext i; fin_cases i <;> simp [turn]

theorem single (h : Single d u v) (hp : 0 < d.g11 (-1))
    (hy : ∀ x ∈ I, d.g12 x = 0) :
    Match d d false turn ∧ turn u = -u ∧ turn v = v := by
  have h0 := congrFun h.left.collapses 0
  simp [OrbitData.gram,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,
    hy (-1) (by norm_num),hp.ne'] at h0
  refine ⟨reversed (fun _ _ => rfl) ?_ (fun _ _ => rfl),?_,?_⟩
  · intro t ht
    simp [orient,hy t ht]
  · ext i; fin_cases i <;> simp [turn,h0]
  · ext i; fin_cases i <;> simp [turn,h.fixed]

#print axioms of_single
#print axioms reversed
#print axioms single
end PC3461.LensMaps
end
