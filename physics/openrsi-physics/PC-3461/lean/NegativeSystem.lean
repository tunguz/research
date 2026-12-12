import PositiveReduction
import PositiveUnique

/- Scalar boundary problem for nonzero twist. G,P,Q are the warp,
the norm squared of the rotation generator, and G times the determinant.
The two flux equations have no singular denominators at the two axes. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Negative
open PositiveReduction PositiveTwist OrbitFlow

variable {a b Λ c k K x : ℝ} {d : OrbitData} {G P Q : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

structure System (Λ c K a b : ℝ) (G P Q : ℝ → ℝ) : Prop where
  ordered : a < b
  cg : ContDiffOn ℝ ∞ G (Icc a b)
  cp : ContDiffOn ℝ ∞ P (Icc a b)
  cq : ContDiffOn ℝ ∞ Q (Icc a b)
  pg : ∀ x ∈ (Icc a b), 0 < G x
  pp : ∀ x ∈ (Icc a b), 0 < P x
  pq : ∀ x ∈ (Ioo a b), 0 < Q x
  qa : Q a = 0
  qb : Q b = 0
  la : 0 < derivWithin Q (Icc a b) a
  lb : derivWithin Q (Icc a b) b < 0
  acc : ∀ x ∈ (Ioo a b), HasDerivAt (deriv Q) (-2*c - 6*Λ*G x) x
  u : ∀ x ∈ (Ioo a b), HasDerivAt (fun y => Q y * (deriv G y/G y))
    (P x/G x - 2*c - 2*Λ*G x) x
  v : ∀ x ∈ (Ioo a b), HasDerivAt (fun y => Q y * (deriv P y/P y))
    (K/(G x*P x^2) - P x/G x - 2*Λ*G x) x

/- Values of derivatives outside the closed interval must not influence
the continuous extension of the energy flux. -/
private theorem flux_cont (h : System Λ c K a b G P Q) (k : ℝ) :
    ContinuousOn (fun x => Q x * energy Λ c k (G x) (P x) (Q x) (deriv Q x)
      (deriv G x/G x) (deriv P x/P x)) I := by
  have hu := uniqueDiffOn_Icc h.ordered
  have gd := (h.cg.derivWithin hu (m := ∞) (by simp)).continuousOn
  have pd := (h.cp.derivWithin hu (m := ∞) (by simp)).continuousOn
  have qd := (h.cq.derivWithin hu (m := ∞) (by simp)).continuousOn
  have cg := h.cg.continuousOn
  have cp := h.cp.continuousOn
  have cq := h.cq.continuousOn
  have g0 := fun x hx => (h.pg x hx).ne'
  have p0 := fun x hx => (h.pp x hx).ne'
  have cw : ContinuousOn (fun x => Q x * energy Λ c k (G x) (P x) (Q x)
      (derivWithin Q I x) (derivWithin G I x/G x) (derivWithin P I x/P x)) I := by
    have cu := gd.div cg g0
    have cv := pd.div cp p0
    have ck : ContinuousOn (fun x => k^2/(G x * P x^2)) I :=
      continuousOn_const.div (cg.mul (cp.pow 2))
        (fun x hx => mul_ne_zero (g0 x hx) (pow_ne_zero 2 (p0 x hx)))
    have c₀ := cp.div cg g0
    exact cq.mul ((((qd.mul ((continuousOn_const.mul cu).add cv)).sub
      (cq.mul (((cu.pow 2).add (cu.mul cv)).add (cv.pow 2)))).sub
      (continuousOn_const.mul ((c₀.sub continuousOn_const).sub (continuousOn_const.mul cg)))).sub
      ((ck.sub c₀).sub (continuousOn_const.mul cg)))
  apply cw.congr
  intro x hx
  rcases hx.1.eq_or_lt with eq|l
  · subst x; simp [h.qa]
  rcases hx.2.eq_or_lt with eq|r
  · subst x; simp [h.qb]
  have hn : I ∈ 𝓝 x := Icc_mem_nhds l r
  simp only [derivWithin_of_mem_nhds hn]

private theorem unweight {f : ℝ → ℝ} {z : ℝ} (hx : x ∈ J) (hf : ContDiffOn ℝ ∞ f I)
    (hp : 0 < f x) (hq : ContDiffOn ℝ ∞ Q I) (pq : 0 < Q x)
    (hz : HasDerivAt (fun y => Q y * (deriv f y/f y)) z x) :
    HasDerivAt (fun y => deriv f y/f y) ((z-deriv Q x*(deriv f x/f x))/Q x) x := by
  have hd := (dif2 hf hx).fun_div (dif hf hx) hp.ne'
  have he := hz.unique ((dif hq hx).fun_mul hd)
  refine hd.congr_deriv ?_
  rw [eq_div_iff pq.ne']
  linarith

theorem System.interior {om : ℝ → ℝ} (h : System Λ c K a b G P Q) (hk : k^2 = K)
    (ho : ∀ x ∈ J, HasDerivAt om (k/(G x*P x^2)) x) :
    InteriorFlow Λ c k a b G P Q (deriv Q) (fun y => deriv G y/G y)
      (fun y => deriv P y/P y) om := by
  refine ⟨fun _ hx => h.pg _ (Ioo_subset_Icc_self hx),
    fun _ hx => h.pp _ (Ioo_subset_Icc_self hx), h.pq, h.qa, flux_cont h k,
    ?_, ?_, fun _ hx => dif h.cq hx, h.acc, ?_, ?_, ho⟩
  · intro x hx
    have gp := (h.pg x (Ioo_subset_Icc_self hx)).ne'
    refine (dif h.cg hx).congr_deriv ?_
    field_simp
  · intro x hx
    have pp := (h.pp x (Ioo_subset_Icc_self hx)).ne'
    refine (dif h.cp hx).congr_deriv ?_
    field_simp
  · exact fun x hx => unweight hx h.cg (h.pg x (Ioo_subset_Icc_self hx)) h.cq (h.pq x hx) (h.u x hx)
  · intro x hx
    unfold V
    rw [hk]
    exact unweight hx h.cp (h.pp x (Ioo_subset_Icc_self hx)) h.cq (h.pq x hx) (h.v x hx)

/-- Sufficiency. Any smooth solution of the flux equations with the two
simple zeros and positive rotation constant reconstructs the exact
registered data. There is no extra radial constraint to test. -/
theorem realize (h : System Λ c K a b G P Q) (hK : 0 < K) :
    ∃ d : OrbitData, RegularSphericalData a b d ∧ VacuumEquations Λ a b d ∧
      d.gamma = G ∧ d.g11 = P ∧ EqOn (PositiveReduction.Q d) Q I ∧
      ∀ x ∈ J, twist d x = Real.sqrt K := by
  let k := Real.sqrt K
  have hk : 0 < k := Real.sqrt_pos.mpr hK
  obtain ⟨om, hom, ho⟩ := twist_exists (k := k) h.ordered h.cg h.cp h.pg h.pp
  have ax := axisData_of_profile h.ordered h.cg h.cp h.cq hom h.pg h.pp h.pq
    h.qa h.qb h.la h.lb hk ho
  have fl := h.interior (Real.sq_sqrt hK.le) ho
  refine ⟨_, horizonData_regular ax, vacuum_of_flow fl, rfl, rfl, ?_, ?_⟩
  · intro x hx
    unfold PositiveReduction.Q
    rw [horizonData_det _ _ _ _ (h.pp x hx).ne']
    change G x * (Q x/G x) = Q x
    have hg := (h.pg x hx).ne'
    field_simp
  · intro x hx
    have hg := (fl.posG x hx).ne'
    have hp := (fl.posP x hx).ne'
    change G x * (P x * deriv (fun y => P y * om y) x - P x * om x * deriv P x) = k
    rw [((dif h.cp hx).fun_mul (ho x hx)).deriv]
    field_simp
    ring

#print axioms System.interior
#print axioms realize
end PC3461.Negative
end
