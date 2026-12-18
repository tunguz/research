import PositiveGlobalRigid

/-! Necessity of both continuous parameters under local isometries
of the horizon metric and one-form. No condition is imposed on how
the angular coordinates or the orbit parameter are transformed. -/
open Set Filter Topology BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace PC3461.PositiveGlobal

variable {d e : OrbitData} {f : Point → Point} {p : Point}
    {Λ m a c n b k : ℝ}

/-- Every interior isometry germ preserves the dimensionless parameters.
For a nonconstant profile it also preserves the signed volume
coordinate after the two axes have been ordered by warp value. -/
theorem local_parameters (hl : 0 < Λ)
    (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (q : Positive.Profile Λ m a c d) (w : Positive.Profile Λ n b k e)
    (h : ∀ᶠ z in 𝓝 p, onChart d e f z) :
    |a|/m = |b|/n ∧ c/m = k/n ∧ (a = 0 ↔ b = 0) ∧
    (a ≠ 0 → ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ a/m = u*(b/n) ∧
      ∀ᶠ z in 𝓝 p, (f z).1 = u*z.1) := by
  have hm := (abs_nonneg a).trans_lt q.positive
  have hn := (abs_nonneg b).trans_lt w.positive
  obtain ⟨r,hr,he⟩ := warp_scale hl rd re q w h
  have hx := h.self_of_nhds
  have hd := warp_derivative hx.2.2.1 he
  have hz : a = 0 ↔ b = 0 := by
    constructor
    · intro ha
      obtain ⟨v,hv⟩ := hx.2.2.2.1 (1,0,0)
      have eq := hd v
      rw [hv,ha] at eq
      simpa using eq
    intro hb
    have eq := hd (1,0,0)
    rw [hb] at eq
    simpa [hr.ne'] using eq.symm
  by_cases ha : a = 0
  · have hb := hz.mp ha
    have hv := invariant_eq rd re hx Λ
    rw [norm_formula rd q hx.1,norm_formula re w hx.2.1,
      q.warp (Ioo_subset_Icc_self hx.1),w.warp (Ioo_subset_Icc_self hx.2.1)] at hv
    simp only [numerator,ha,hb,zero_mul,add_zero] at hv
    refine ⟨by simp [ha,hb],?_,hz,fun ne => (ne ha).elim⟩
    rw [div_eq_div_iff hm.ne' hn.ne']
    rw [div_eq_div_iff (by positivity) (by positivity)] at hv
    apply mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hm) hn).ne'
    linear_combination hv
  have hb : b ≠ 0 := mt hz.mpr ha
  let u := r*a/b
  let v := (r*m-n)/b
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hr.ne' ha) hb
  have hy : ∀ᶠ z in 𝓝 p, (f z).1 = u*z.1+v := by
    filter_upwards [he] with z hh
    unfold u v
    field_simp
    linarith
  obtain ⟨hv,hu',hall⟩ := chart_rigid rd re q w h hu hy
  have hmn : n = r*m := (sub_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right hb)).symm
  have hs : a/m = u*(b/n) := by
    rw [hmn]
    unfold u
    field_simp
  have hc : c/m = k/n := by
    have eq := hall 0 (by norm_num)
    have hq := q.radial 0 (by norm_num)
    have hw := w.radial 0 (by norm_num)
    rw [q.warp (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1)] at hq
    rw [w.warp (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1)] at hw
    simp [hv] at eq hq hw
    rw [eq] at hw
    rw [div_eq_div_iff hm.ne' hn.ne']
    linear_combination m*hw - n*hq
  refine ⟨?_,hc,hz,fun _ => ⟨u,hu',hs,?_⟩⟩
  · have ab := congrArg abs hs
    have hau : |u| = 1 := by rcases hu' with e|e <;> simp [e]
    simpa only [abs_mul,abs_div,hau,one_mul,abs_of_pos hm,abs_of_pos hn] using ab
  simpa only [hv,add_zero] using hy

#print axioms local_parameters
end PC3461.PositiveGlobal
end
