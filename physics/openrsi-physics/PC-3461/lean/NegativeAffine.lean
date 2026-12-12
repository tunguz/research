import NegativeReduction
import NegativeEstimates
import NegativeGronwall

/- A zero second derivative at just one axis suffices for affinity.
   The singular flux equation bounds the third derivative by the running
   maximum of the second derivative on each proper initial segment. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false

namespace PC3461.NegativeAffine
open PositiveReduction NegativeEstimates NegativeGronwall

variable {a b : ℝ} {d : OrbitData}
local notation "I" => Icc a b
local notation "J" => Ioo a b

private theorem diff {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f I) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt f (derivWithin f I x) x :=
  (h.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private theorem unweight {δ B M x q g w : ℝ} (hd : 0 < δ) (hb : 0 < B)
    (hm : 0 ≤ M) (hx : 0 < x) (hq : δ*x ≤ q) (hg : 0 < g) (gb : g ≤ B)
    (hf : |q^3*w/g| ≤ 10*(B*x)^2*M*x) : |w| ≤ 10*B^3/δ^3*M := by
  have pq := (mul_pos hd hx).trans_le hq
  rw [abs_div, abs_mul, abs_pow, abs_of_pos pq, abs_of_pos hg, div_le_iff₀ hg] at hf
  apply le_of_mul_le_mul_left _ (pow_pos pq 3)
  calc
    q^3*|w| ≤ 10*(B*x)^2*M*x*g := hf
    _ ≤ 10*(B*x)^2*M*x*B := mul_le_mul_of_nonneg_left gb (by positivity)
    _ = (δ*x)^3*(10*B^3/δ^3*M) := by field_simp
    _ ≤ q^3*(10*B^3/δ^3*M) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 3) (by positivity)

private theorem bounds {G q : ℝ → ℝ} (hab : a < b)
    (cg : ContinuousOn G I) (pg : ∀ x ∈ I, 0 < G x)
    (cq : ContDiffOn ℝ ∞ q I) (qa : q a = 0) :
    ∃ B : ℝ, 0 < B ∧ (∀ x ∈ I, G x ≤ B) ∧ ∀ x ∈ J, q x ≤ B*(x-a) := by
  have cd := (cq.derivWithin (uniqueDiffOn_Icc hab) (m := ∞) (by simp)).continuousOn
  obtain ⟨B, hb⟩ := isCompact_Icc.bddAbove_image (cg.add cd.abs)
  have hu (x : ℝ) (hx : x ∈ I) : G x + |derivWithin q I x| ≤ B := hb ⟨x,hx,rfl⟩
  have hG (x : ℝ) (hx : x ∈ I) : G x ≤ B := by linarith [hu x hx, abs_nonneg (derivWithin q I x)]
  have ha := left_mem_Icc.mpr hab.le
  refine ⟨B, (pg a ha).trans_le (hG a ha), hG, ?_⟩
  intro x hx
  have hc := cq.continuousOn.mono (Icc_subset_Icc le_rfl hx.2.le)
  have hs : |q x - q a| ≤ B*(x-a) := by
    apply slope_bound hx.1 hc
    intro y hy
    have hy' : y ∈ J := ⟨hy.1, hy.2.trans hx.2⟩
    have hiy := Ioo_subset_Icc_self hy'
    exact ⟨_, diff cq hy', by linarith [hu y hiy, pg y hiy]⟩
  rw [qa, sub_zero] at hs
  exact (le_abs_self _).trans hs

private theorem zero_second {G q u w : ℝ → ℝ} (hab : a < b)
    (cg : ContinuousOn G I) (pg : ∀ x ∈ I, 0 < G x)
    (cq : ContDiffOn ℝ ∞ q I) (pq : ∀ x ∈ J, 0 < q x)
    (qa : q a = 0) (la : 0 < derivWithin q I a)
    (cu : ContinuousOn u I) (cw : ContinuousOn w I)
    (ua : u a = 0) (du : ∀ x ∈ J, HasDerivAt u (w x) x)
    (ode : ∀ x ∈ J, HasDerivAt (fun y => q y^3*w y/G y) (-10*q x^2*u x) x) :
    ∀ t ∈ J, u t = 0 := by
  obtain ⟨B,hb,gB,qB⟩ := bounds hab cg pg cq qa
  let F := fun y => q y^3*w y/G y
  have fc : ContinuousOn F I :=
    ((cq.continuousOn.pow 3).mul cw).div cg (fun x hx => (pg x hx).ne')
  have fa : F a = 0 := by simp [F, qa]
  intro t ht
  obtain ⟨δ,hd,hq⟩ := lower hab ht cq qa la pq
  let C := 10*B^3/δ^3
  have cp : 0 < C := by unfold C; positivity
  have bounded (x : ℝ) (hx : x ∈ Ioo a t) (M : ℝ) (hM : ∀ y ∈ Icc a x, |u y| ≤ M) :
      |w x| ≤ C*M := by
    have hx' : x ∈ J := ⟨hx.1, hx.2.trans ht.2⟩
    have xi := Ioo_subset_Icc_self hx'
    have hm := (abs_nonneg _).trans (hM x (right_mem_Icc.mpr hx.1.le))
    apply unweight hd hb hm (sub_pos.mpr hx.1) (hq x hx) (pg x xi) (gB x xi)
    change |F x| ≤ _
    rw [← sub_zero (F x), ← fa]
    apply slope_bound hx.1 (fc.mono (Icc_subset_Icc le_rfl hx'.2.le))
    intro y hy
    have jy : y ∈ J := ⟨hy.1, hy.2.trans hx'.2⟩
    have qy : q y ≤ B*(x-a) :=
      (qB y jy).trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hb.le)
    refine ⟨_, ode y jy, ?_⟩
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 10), abs_pow,
      abs_of_pos (pq y jy)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pq y jy).le qy 2) (by norm_num))
      (hM y (Ioo_subset_Icc_self hy)) (abs_nonneg _) (by positivity)
  have step (x : ℝ) (hx : x ∈ Ioo a t) (M : ℝ) (hM : ∀ y ∈ Icc a x, |u y| ≤ M)
      (s : ℝ) (hs : s ∈ Icc a x) : |u x| ≤ |u s| + C*M*(x-s) := by
    rcases hs.2.eq_or_lt with he|he
    · rw [he]; simp
    have hu : |u x-u s| ≤ C*M*(x-s) := by
      apply slope_bound he (cu.mono (Icc_subset_Icc hs.1 (hx.2.trans ht.2).le))
      intro y hy
      have jy : y ∈ Ioo a t := ⟨hs.1.trans_lt hy.1, hy.2.trans hx.2⟩
      exact ⟨_, du y ⟨jy.1, jy.2.trans ht.2⟩, bounded y jy M
        (fun z hz => hM z ⟨hz.1, hz.2.trans hy.2.le⟩)⟩
    linarith [abs_sub_abs_le_abs_sub (u x) (u s)]
  exact abs_eq_zero.mp (vanish ht.1 cp (cu.abs.mono (Icc_subset_Icc le_rfl ht.2.le))
    (fun _ _ => abs_nonneg _) (by simp [ua]) step t (right_mem_Icc.mpr ht.1.le))

/-- An axis test for the affine family, from the original regularity and
vacuum hypotheses. Both derivatives at the axis are taken inside the interval. -/
theorem affine_iff (h : RegularSphericalData a b d) (v : VacuumEquations (-1) a b d) :
    (∃ m s : ℝ, EqOn d.gamma (fun x => m+s*x) I) ↔
      derivWithin (derivWithin d.gamma I) I a = 0 := by
  have hu := uniqueDiffOn_Icc h.interval_nonempty
  have ha := left_mem_Icc.mpr h.interval_nonempty.le
  constructor
  · rintro ⟨m,s,e⟩
    have ed : EqOn (derivWithin d.gamma I) (fun _ => s) I := by
      intro x hx
      rw [derivWithin_congr e (e hx)]
      have hs := (((hasDerivAt_id' x).const_mul s).const_add m)
      simpa only [mul_one] using hs.hasDerivWithinAt.derivWithin (hu x hx)
    rw [derivWithin_congr ed (ed ha)]
    exact (hasDerivAt_const a s).hasDerivWithinAt.derivWithin (hu a ha)
  intro hz
  obtain ⟨_,_,_,_,_,sys⟩ := Negative.necessary (by norm_num) h v
  let A := derivWithin d.gamma I
  let B := derivWithin A I
  let W := derivWithin B I
  have ca : ContDiffOn ℝ ∞ A I := ((contDiffOn_infty_iff_derivWithin hu).mp h.smooth_gamma).2
  have cb : ContDiffOn ℝ ∞ B I := ((contDiffOn_infty_iff_derivWithin hu).mp ca).2
  have cw : ContDiffOn ℝ ∞ W I := ((contDiffOn_infty_iff_derivWithin hu).mp cb).2
  have eb (x : ℝ) (hx : x ∈ J) : B x = iteratedDeriv 2 d.gamma x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine (diff ca hx).deriv.symm.trans ?_
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (diff h.smooth_gamma hy).deriv.symm
  have ew (x : ℝ) (hx : x ∈ J) : W x = iteratedDeriv 3 d.gamma x := by
    rw [iteratedDeriv_succ]
    refine (diff cb hx).deriv.symm.trans ?_
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact eb y hy
  have ode (x : ℝ) (hx : x ∈ J) :
      HasDerivAt (fun y => Q d y^3*W y/d.gamma y) (-10*Q d x^2*B x) x := by
    rw [eb x hx, show (-10:ℝ) = 10*(-1) by norm_num]
    apply (flux h v x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [ew y hy]
  have bz := zero_second h.interval_nonempty h.smooth_gamma.continuousOn h.gamma_positive
    sys.cq sys.pq sys.qa sys.la cb.continuousOn cw.continuousOn hz (fun _ hx => diff cb hx) ode
  have ac (x : ℝ) (hx : x ∈ J) : A x = A a := by
    have z : |A x - A a| ≤ 0*(x-a) := by
      apply slope_bound hx.1 (ca.continuousOn.mono (Icc_subset_Icc le_rfl hx.2.le))
      intro y hy
      have jy : y ∈ J := ⟨hy.1, hy.2.trans hx.2⟩
      refine ⟨B y, diff ca jy, ?_⟩
      rw [bz y jy, abs_zero]
    simpa only [zero_mul, abs_nonpos_iff, sub_eq_zero] using z
  refine ⟨d.gamma a - A a*a, A a, ?_⟩
  intro x hx
  change d.gamma x = d.gamma a - A a*a + A a*x
  rcases hx.1.eq_or_lt with he|he
  · rw [← he]; ring
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope d.gamma A he
    (h.smooth_gamma.continuousOn.mono (Icc_subset_Icc le_rfl hx.2))
    (fun _ ht => diff h.smooth_gamma ⟨ht.1, ht.2.trans_le hx.2⟩)
  rw [ac y ⟨hy.1, hy.2.trans_le hx.2⟩] at ey
  linarith [(eq_div_iff (sub_ne_zero.mpr he.ne')).mp ey]

#print axioms affine_iff
end PC3461.NegativeAffine
