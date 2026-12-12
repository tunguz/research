import Comparison

/- The actual regularity equations fix a collapsing generator up to sign.
   An interval reflection negates both one-sided derivatives, hence preserves
   the regular generator length. -/
open Set Matrix BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.LensAxes

abbrev V := Fin 2 → ℝ
local notation "I" => Icc (-1:ℝ) 1
variable {d e : OrbitData} {x : ℝ} {u v : V}

private theorem scaled_norm (d : OrbitData) (v : V) (s : ℝ) :
    d.axisNormSquared (s • v) = fun y => s^2 * d.axisNormSquared v y := by
  funext y
  simp [OrbitData.axisNormSquared, Matrix.mulVec_apply_eq_sum, dotProduct, Fin.sum_univ_two]
  ring

private theorem norm_diff (h : RegularSphericalData (-1) 1 d) (u : V) :
    DifferentiableOn ℝ (d.axisNormSquared u) I := by
  have a := h.smooth_g11.differentiableOn (by simp)
  have b := h.smooth_g12.differentiableOn (by simp)
  have c := h.smooth_g22.differentiableOn (by simp)
  change DifferentiableOn ℝ (fun t => d.axisNormSquared u t) I
  simp [OrbitData.axisNormSquared, Matrix.mulVec_apply_eq_sum, dotProduct,
    Fin.sum_univ_two, OrbitData.gram]
  fun_prop

private theorem nonzero (h : RegularAxis (-1) 1 x d v) : v ≠ 0 := by
  intro hz
  have a := h.no_conical_defect
  have b : d.axisNormSquared v = Function.const ℝ 0 := by
    funext t
    simp [hz,OrbitData.axisNormSquared]
  rw [b, derivWithin_const, Pi.zero_apply, mul_zero] at a
  norm_num at a

/-- No extra choice of an angular period is possible at a regular axis. -/
theorem unique (h : RegularSphericalData (-1) 1 d) (hx : x ∈ I)
    (hu : RegularAxis (-1) 1 x d u) (hv : RegularAxis (-1) 1 x d v) :
    u = v ∨ u = -v := by
  have row (w : V) (hw : RegularAxis (-1) 1 x d w) :
      d.g11 x*w 0 + d.g12 x*w 1 = 0 ∧ d.g12 x*w 0 + d.g22 x*w 1 = 0 := by
    have he := hw.collapses
    constructor
    · simpa [OrbitData.gram, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] using
        congrFun he 0
    · simpa [OrbitData.gram, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] using
        congrFun he 1
  obtain ⟨u1,u2⟩ := row u hu
  obtain ⟨v1,v2⟩ := row v hv
  have det : u 0*v 1 - u 1*v 0 = 0 := by
    apply mul_left_cancel₀ hu.positive_trace.ne'
    linear_combination v 1*u1 - u 1*v1 - v 0*u2 + u 0*v2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, u = s • v := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro he
        exact nonzero hv (by ext i; fin_cases i <;> simp [h0,he])
      refine ⟨u 1/v 1, ?_⟩
      ext i
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · field_simp
        linarith
      · field_simp
    · refine ⟨u 0/v 0, ?_⟩
      ext i
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      · field_simp
      · field_simp
        linarith
  have ds := ((norm_diff h v x hx).hasDerivWithinAt.const_mul (s^2)).derivWithin
    (uniqueDiffOn_Icc h.interval_nonempty x hx)
  have eq := hu.no_conical_defect
  rw [hs, scaled_norm, ds, mul_left_comm, hv.no_conical_defect] at eq
  have sq : s^2 = 1 := by linarith
  rcases sq_eq_one_iff.mp sq with he|he
  · exact Or.inl (by simpa [he] using hs)
  · exact Or.inr (by simpa [he] using hs)

def pair (d : OrbitData) (x : ℝ) (u v : V) := dotProduct u ((d.gram x).mulVec v)

def orient (swap : Bool) (x : ℝ) : ℝ := if swap then -x else x

/-- Conditions on the angular derivative of an isometry after aligning
the torus actions, fixing the warp normalization and centering x. -/
structure Match (d e : OrbitData) (swap : Bool) (F : V ≃ₗ[ℝ] V) : Prop where
  gram : ∀ x ∈ I, ∀ u v, pair d x u v = pair e (orient swap x) (F u) (F v)
  det : EqOn d.determinant (e.determinant ∘ orient swap) I
  rotation : F ![1,0] = ![1,0]

variable {swap : Bool} {F : V ≃ₗ[ℝ] V}

private theorem maps (swap : Bool) : MapsTo (orient swap) I I := by
  intro y hy
  cases swap
  · exact hy
  · change -y ∈ I
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

private theorem change_slope {f g : ℝ → ℝ} (hx : x ∈ I) (hg : DifferentiableOn ℝ g I)
    (eq : EqOn f (g ∘ orient swap) I) :
    derivWithin f I x = derivWithin g I (orient swap x) * orient swap 1 := by
  have du := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x hx
  have hφ : HasDerivAt (orient swap) (orient swap 1) x := by
    cases swap
    · exact hasDerivAt_id' x
    · exact (hasDerivAt_id' x).neg
  rw [derivWithin_congr eq (eq hx)]
  exact (((hg _ (maps swap hx)).hasDerivWithinAt).comp x hφ.hasDerivWithinAt
    (maps swap)).derivWithin du

/-- A matched Gram field sends every regular axis to a regular axis, for
both directions of the interval, with no arbitrary rescaling of its vector. -/
theorem Match.transport (m : Match d e swap F) (h : RegularSphericalData (-1) 1 e)
    (hx : x ∈ I) (hu : RegularAxis (-1) 1 x d u)
    (hv : RegularAxis (-1) 1 (orient swap x) e v) :
    F u = v ∨ F u = -v := by
  apply unique h (maps swap hx) _ hv
  refine ⟨hv.positive_trace,?_,?_⟩
  · have he : ∀ z, dotProduct z ((e.gram (orient swap x)).mulVec (F u)) = 0 := by
      intro z
      obtain ⟨y,rfl⟩ := F.surjective z
      change pair e _ _ _ = _
      rw [← m.gram x hx y u]
      simp [pair,hu.collapses]
    ext i
    simpa using he (Pi.single i 1)
  · have da := h.smooth_g11.differentiableOn (by simp)
    have db := h.smooth_g12.differentiableOn (by simp)
    have dc := h.smooth_g22.differentiableOn (by simp)
    have dD : DifferentiableOn ℝ e.determinant I := (da.mul dc).sub (db.pow 2)
    have equ : EqOn (d.axisNormSquared u) (e.axisNormSquared (F u) ∘ orient swap) I :=
      fun t ht => m.gram t ht u u
    have slope := hu.no_conical_defect
    rw [change_slope hx dD m.det, change_slope hx (norm_diff h (F u)) equ] at slope
    cases swap <;> simp only [orient, ite_false, ite_true, Bool.false_eq_true,
      mul_one, mul_neg_one, neg_mul_neg] at slope ⊢ <;> exact slope

#print axioms unique
#print axioms Match.transport
end PC3461.LensAxes
end
