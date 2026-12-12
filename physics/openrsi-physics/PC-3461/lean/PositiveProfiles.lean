import Comparison

/- Recover the entire normalized radial profile once affinity is known.
   The proof allows both signs of c and uses no division by the angular
   coefficient g11, which can vanish at a single-rotation axis. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.PositiveProfiles

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1
variable {Λ c m a : ℝ} {d : OrbitData}

private def cubic (Λ c m a x : ℝ) : ℝ :=
  (1-x^2)*(c + 3*Λ*m + Λ*a*x)

private def slope (Λ c m a x : ℝ) : ℝ :=
  Λ*a - (2*(c+3*Λ*m)*x + 3*Λ*a*x^2)

private theorem cubic_deriv (x : ℝ) :
    HasDerivAt (cubic Λ c m a) (slope Λ c m a x) x := by
  have hx := hasDerivAt_id' x
  refine (((hx.fun_pow 2).const_sub 1).fun_mul
    ((hx.const_mul (Λ*a)).const_add (c+3*Λ*m))).congr_deriv ?_
  unfold slope
  norm_num
  ring

private theorem slope_deriv (x : ℝ) :
    HasDerivAt (slope Λ c m a) (-2*c - 6*Λ*(m + a*x)) x := by
  have hx := hasDerivAt_id' x
  refine ((((hx.const_mul (2*(c+3*Λ*m))).fun_add
    ((hx.fun_pow 2).const_mul (3*Λ*a))).const_sub (Λ*a))).congr_deriv ?_
  norm_num
  ring

/-- Uniqueness of the Dirichlet solution via two applications of the MVT. -/
private theorem dirichlet {Q : ℝ → ℝ}
    (smooth : ContDiffOn ℝ ∞ Q I) (left : Q (-1) = 0) (right : Q 1 = 0)
    (ode : ∀ x ∈ J, HasDerivAt (deriv Q) (-2*c - 6*Λ*(m + a*x)) x) :
    EqOn Q (cubic Λ c m a) I := by
  let F := fun x => Q x - cubic Λ c m a x
  let H := fun x => deriv Q x - slope Λ c m a x
  have hc : ContinuousOn F I := smooth.continuousOn.sub
    (fun x _ => (cubic_deriv x).continuousAt.continuousWithinAt)
  have hF (x : ℝ) (hx : x ∈ J) : HasDerivAt F (H x) x := by
    have hd := (smooth.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    exact hd.hasDerivAt.fun_sub (cubic_deriv x)
  have hH (x : ℝ) (hx : x ∈ J) : HasDerivAt H 0 x := by
    exact ((ode x hx).fun_sub (slope_deriv x)).congr_deriv (sub_self _)
  have hd : DifferentiableOn ℝ H J :=
    fun x hx => (hH x hx).differentiableAt.differentiableWithinAt
  have he : EqOn (deriv H) 0 J := fun x hx => (hH x hx).deriv
  have hl : F (-1) = 0 := by norm_num [F, cubic, left]
  have hr : F 1 = 0 := by norm_num [F, cubic, right]
  obtain ⟨z, hz, hzero⟩ := exists_hasDerivAt_eq_slope F H (by norm_num : (-1:ℝ) < 1) hc hF
  rw [hl, hr, sub_self, zero_div] at hzero
  intro x hx
  apply sub_eq_zero.mp
  change F x = 0
  rcases hx.1.eq_or_lt with h | h
  · rwa [← h]
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope F H h
    (hc.mono (Icc_subset_Icc le_rfl hx.2)) (fun y hy => hF y ⟨hy.1, hy.2.trans_le hx.2⟩)
  have htJ : t ∈ J := ⟨ht.1, ht.2.trans_le hx.2⟩
  rw [isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd he htJ hz, hzero, hl,
    sub_zero] at ht'
  simpa using (eq_div_iff (sub_ne_zero.mpr h.ne')).mp ht' |>.symm

private theorem product_formula (reg : RegularSphericalData (-1) 1 d)
    (aff : EqOn d.gamma (fun x => m + a*x) I)
    (hq : EqOn (fun x => d.gamma x * d.determinant x) (cubic Λ c m a) I)
    (recP : ∀ x ∈ J, d.g11 x = d.gamma x * (2*c + 2*Λ*d.gamma x +
      deriv d.determinant x * deriv d.gamma x + d.determinant x * deriv (deriv d.gamma) x)) :
    EqOn (fun x => d.gamma x * d.g11 x)
      (fun x => c*(d.gamma x)^2 + (c+2*Λ*m)*(m^2-a^2)) I := by
  have hg := reg.smooth_gamma.continuousOn
  refine EqOn.of_subset_closure (s := J) ?_ (hg.mul reg.smooth_g11.continuousOn)
    ((continuousOn_const.mul (hg.pow 2)).add continuousOn_const)
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])
  intro x hx
  have xI := Ioo_subset_Icc_self hx
  have he : d.gamma =ᶠ[𝓝 x] (fun y => m + a*y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using aff hy
  have hd : deriv (fun y : ℝ => m + a*y) = (fun _ => a) := by
    funext y
    rw [deriv_const_add, deriv_const_mul_id]
  have hz : deriv (deriv d.gamma) x = 0 := by
    rw [he.deriv.deriv_eq, hd, deriv_const']
  have ag (y : ℝ) (hy : y ∈ I) : d.gamma y = m+a*y := aff hy
  have hp : 0 < m+a*x := by
    rw [← ag x xI]
    exact reg.gamma_positive x xI
  have hdet : d.determinant =ᶠ[𝓝 x] (fun y => cubic Λ c m a y / (m+a*y)) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    have hy' : 0 < m+a*y := by
      rw [← ag y hy]
      exact reg.gamma_positive y hy
    apply (eq_div_iff hy'.ne').mpr
    rw [mul_comm, ← ag y hy]
    exact hq hy
  have hgd : HasDerivAt (fun y : ℝ => m+a*y) a x :=
    (((hasDerivAt_id' x).const_mul a).const_add m).congr_deriv (mul_one a)
  have hDd := ((cubic_deriv (Λ := Λ) (c := c) (m := m) (a := a) x).fun_div hgd hp.ne').deriv
  change d.gamma x * d.g11 x = c * (d.gamma x)^2 + (c+2*Λ*m)*(m^2-a^2)
  rw [recP x hx, hz, he.deriv_eq, hd, aff xI, hdet.deriv_eq, hDd]
  unfold slope cubic
  field_simp
  ring

/-- The two-axis conditions force this parameter domain and determine Q and GP. -/
theorem profile (hl : 0 < Λ) (reg : RegularSphericalData (-1) 1 d)
    (aff : EqOn d.gamma (fun x => m + a*x) I)
    (ode : ∀ x ∈ J, HasDerivAt (deriv (fun y => d.gamma y * d.determinant y))
      (-2*c - 6*Λ*d.gamma x) x)
    (recP : ∀ x ∈ J, d.g11 x = d.gamma x * (2*c + 2*Λ*d.gamma x +
      deriv d.determinant x * deriv d.gamma x + d.determinant x * deriv (deriv d.gamma) x)) :
    |a| < m ∧ 0 < c + Λ*m ∧ Λ*|a| ≤ c + Λ*m ∧
    (∀ x ∈ I, d.gamma x * d.determinant x = (1-x^2)*(c + 3*Λ*m + Λ*a*x)) ∧
    (∀ x ∈ I, d.gamma x * d.g11 x = c*(d.gamma x)^2 + (c + 2*Λ*m)*(m^2-a^2)) := by
  have hs : ContDiffOn ℝ ∞ d.determinant I :=
    (reg.smooth_g11.mul reg.smooth_g22).sub (reg.smooth_g12.pow 2)
  have hq := dirichlet (Λ := Λ) (c := c) (m := m) (a := a) (reg.smooth_gamma.mul hs)
    (by rw [reg.determinant_zero.1, mul_zero]) (by rw [reg.determinant_zero.2, mul_zero])
    (fun x hx => by simpa only [aff (Ioo_subset_Icc_self hx)] using ode x hx)
  have hp {x : ℝ} (hx : x ∈ I) :
      d.gamma x * d.g11 x = c*(d.gamma x)^2 + (c+2*Λ*m)*(m^2-a^2) :=
    product_formula reg aff hq recP hx
  have lo : (-1:ℝ) ∈ I := by norm_num
  have hi : (1:ℝ) ∈ I := by norm_num
  have gl := reg.gamma_positive _ lo
  have gh := reg.gamma_positive _ hi
  rw [aff lo] at gl
  rw [aff hi] at gh
  have am : |a| < m := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hm : 0 < m := (abs_nonneg a).trans_lt am
  have nn : ∀ x ∈ I, 0 ≤ d.g11 x := by
    have hc : closure J = I := closure_Ioo (by norm_num)
    intro x hx
    exact le_on_closure (f := fun _ => 0) (g := d.g11)
      (fun y hy => (reg.angular_positive y hy).1.le)
      continuousOn_const (hc.symm ▸ reg.smooth_g11.continuousOn) (hc.symm ▸ hx)
  have el : d.g11 (-1) = 2*m*(c+Λ*m+Λ*a) := by
    apply mul_left_cancel₀ (reg.gamma_positive _ lo).ne'
    rw [hp lo, aff lo]
    ring
  have eh : d.g11 1 = 2*m*(c+Λ*m-Λ*a) := by
    apply mul_left_cancel₀ (reg.gamma_positive _ hi).ne'
    rw [hp hi, aff hi]
    ring
  have nl := nn _ lo
  have nh := nn _ hi
  rw [el] at nl
  rw [eh] at nh
  have hm2 : 0 < 2*m := by positivity
  have edge : Λ*|a| ≤ c+Λ*m := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
      linarith [nonneg_of_mul_nonneg_right nh hm2]
    · rw [abs_of_nonpos ha]
      linarith [nonneg_of_mul_nonneg_right nl hm2]
  refine ⟨am, ?_, edge, fun _ hx => hq hx, fun _ hx => hp hx⟩
  rcases eq_or_ne a 0 with ha | ha
  · have h0 : (0:ℝ) ∈ I := by norm_num
    have z := hp h0
    rw [aff h0, ha] at z
    have eh0 : d.g11 0 = 2*m*(c+Λ*m) := by
      apply mul_left_cancel₀ hm.ne'
      linarith
    have pos := (reg.angular_positive 0 (by norm_num)).1
    rw [eh0] at pos
    exact pos_of_mul_pos_right pos hm2.le
  · exact (mul_pos hl (abs_pos.mpr ha)).trans_le edge

/-- Dimensionless parameters after reflection and common positive scaling. -/
theorem normalized (am : |a| < m) (pos : 0 < c + Λ*m) (edge : Λ*|a| ≤ c + Λ*m) :
    0 ≤ |a|/m ∧ |a|/m < 1 ∧ Λ*(|a|/m) ≤ c/m+Λ ∧ 0 < c/m+Λ := by
  have hm : 0 < m := (abs_nonneg a).trans_lt am
  have hscale : c/m + Λ = (c + Λ*m)/m := by field_simp
  rw [hscale]
  refine ⟨div_nonneg (abs_nonneg _) hm.le, (div_lt_one hm).mpr am, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right edge hm.le
  · exact div_pos pos hm

/-- Explicit P. Its only denominator is the strictly positive warp factor. -/
def angular (Λ c m a x : ℝ) : ℝ :=
  (c*(m+a*x)^2 + (c+2*Λ*m)*(m^2-a^2))/(m+a*x)

/-- A sum of nonnegative terms throughout the closed interval, valid for
    either sign of c. Its second term is strict inside if a is nonzero. -/
private theorem split_numerator (Λ c m a x : ℝ) :
    c*(m+a*x)^2 + (c+2*Λ*m)*(m^2-a^2) =
      (c+Λ*m-Λ*|a|)*((m+a*x)^2+(m^2-a^2)) +
      Λ*(m-|a|)*((m+|a|)^2-(m+a*x)^2) := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    ring
  · rw [abs_of_nonpos ha]
    ring

private theorem warp_pos (am : |a| < m) {x : ℝ} (hx : x ∈ I) : 0 < m+a*x := by
  have ha : |a*x| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)
  linarith [(abs_lt.mp (ha.trans_lt am)).1]

/-- The parameter inequalities suffice for strict interior positivity,
    and give the correct signs of the two simple zeros of Q. -/
theorem admissible (hl : 0 < Λ) (am : |a| < m)
    (pos : 0 < c + Λ*m) (edge : Λ*|a| ≤ c + Λ*m) :
    (∀ x ∈ I, 0 < m+a*x) ∧
    (∀ x ∈ J, 0 < (1-x^2)*(c+3*Λ*m+Λ*a*x)) ∧
    (∀ x ∈ J, 0 < angular Λ c m a x) ∧
    0 < deriv (fun y => (1-y^2)*(c+3*Λ*m+Λ*a*y)) (-1) ∧
    deriv (fun y => (1-y^2)*(c+3*Λ*m+Λ*a*y)) 1 < 0 := by
  have hm : 0 < m := (abs_nonneg a).trans_lt am
  have hlin (x : ℝ) (hx : x ∈ I) : 0 < c+3*Λ*m+Λ*a*x := by
    linarith [mul_pos hl hm, mul_pos hl (warp_pos am hx)]
  refine ⟨fun _ hx => warp_pos am hx, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply mul_pos _ (hlin x (Ioo_subset_Icc_self hx))
    nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  · intro x hx
    have hg := warp_pos am (Ioo_subset_Icc_self hx)
    unfold angular
    apply div_pos _ hg
    rw [split_numerator]
    have delta : 0 < m^2-a^2 := by
      have h := mul_pos (sub_pos.mpr am) (add_pos_of_pos_of_nonneg hm (abs_nonneg a))
      nlinarith [sq_abs a]
    have ht : 0 < (m+a*x)^2+(m^2-a^2) := add_pos_of_nonneg_of_pos (sq_nonneg _) delta
    rcases eq_or_ne a 0 with ha|ha
    · subst a
      simp only [abs_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_self]
      simpa using mul_pos pos ht
    · have habs : |a*x| < |a| := by
        rw [abs_mul]
        exact mul_lt_of_lt_one_right (abs_pos.mpr ha) (abs_lt.mpr hx)
      have hab := (le_abs_self (a*x)).trans_lt habs
      have hdiff : 0 < (m+|a|)^2-(m+a*x)^2 := by
        nlinarith [mul_pos (sub_pos.mpr (add_lt_add_right hab m))
          (add_pos (add_pos_of_pos_of_nonneg hm (abs_nonneg a)) hg)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr edge) ht.le)
        (mul_pos (mul_pos hl (sub_pos.mpr am)) hdiff)
  · change 0 < deriv (cubic Λ c m a) (-1)
    rw [(cubic_deriv _).deriv]
    unfold slope
    linarith [hlin (-1) (by norm_num)]
  · change deriv (cubic Λ c m a) 1 < 0
    rw [(cubic_deriv _).deriv]
    unfold slope
    linarith [hlin 1 (by norm_num)]

/-- At either axis i, P(i)=2m(c+Λm-Λai). It vanishes exactly at
    saturation of the parameter bound with ai=|a|. Its zero is simple. -/
theorem axis (hl : 0 < Λ) (am : |a| < m) (pos : 0 < c + Λ*m)
    (edge : Λ*|a| ≤ c + Λ*m) {i : ℝ} (hi : i = -1 ∨ i = 1) :
    angular Λ c m a i = 2*m*(c+Λ*m-Λ*a*i) ∧
    0 ≤ angular Λ c m a i ∧
    (angular Λ c m a i = 0 ↔ Λ*|a| = c+Λ*m ∧ a*i = |a|) ∧
    (angular Λ c m a i = 0 → i * deriv (angular Λ c m a) i < 0) := by
  have hm : 0 < m := (abs_nonneg a).trans_lt am
  have hg := warp_pos am (x := i) (by rcases hi with rfl|rfl <;> norm_num)
  have he : angular Λ c m a i = 2*m*(c+Λ*m-Λ*a*i) := by
    apply (div_eq_iff hg.ne').mpr
    rcases hi with rfl|rfl <;> ring
  have ha : a*i ≤ |a| := by
    rcases hi with rfl|rfl
    · simpa using neg_le_abs a
    · simpa using le_abs_self a
  have hb := mul_le_mul_of_nonneg_left ha hl.le
  have hm2 : 0 < 2*m := by positivity
  have iffzero : angular Λ c m a i = 0 ↔ Λ*|a| = c+Λ*m ∧ a*i = |a| := by
    rw [he, mul_eq_zero, or_iff_right hm2.ne']
    constructor
    · intro h
      have heq : Λ*(a*i) = Λ*|a| := by linarith
      exact ⟨by linarith, mul_left_cancel₀ hl.ne' heq⟩
    · rintro ⟨eq, hs⟩
      rw [mul_assoc Λ a i, hs, eq, sub_self]
  refine ⟨he, ?_, iffzero, ?_⟩
  · rw [he]
    exact mul_nonneg hm2.le (by linarith)
  intro hz
  obtain ⟨hedge, hs⟩ := iffzero.mp hz
  have hapos : 0 < |a| := pos_of_mul_pos_right (hedge.symm ▸ pos) hl.le
  have hc : c < 0 := by linarith [mul_lt_mul_of_pos_left am hl]
  have hnum := (div_eq_zero_iff.mp hz).resolve_right hg.ne'
  have hd : HasDerivAt (fun y : ℝ => m+a*y) a i :=
    (((hasDerivAt_id' i).const_mul a).const_add m).congr_deriv (mul_one a)
  have ds : deriv (angular Λ c m a) i = 2*c*a := by
    unfold angular
    rw [(((((hd.fun_pow 2).const_mul c).add_const ((c+2*Λ*m)*(m^2-a^2)))).fun_div hd hg.ne').deriv,
      hnum]
    norm_num
    field_simp
  rw [ds, show i*(2*c*a) = 2*c*(a*i) by ring, hs]
  exact mul_neg_of_neg_of_pos (by linarith) hapos

#print axioms profile
#print axioms normalized
#print axioms admissible
#print axioms axis
end PC3461.PositiveProfiles
end
