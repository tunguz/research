import PositiveGlobalLens

/-! The same coordinate change pulls back all three fields, including
the Gaussian null coefficient fixed by the intrinsic equation. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace PC3461.PositiveGlobal
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global
open PositiveReduction
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d} {Λ t : ℝ}

theorem normalized_base {b : ℝ} {D : OrbitData} (hl : 0 < Λ)
    (r : RegularSphericalData 0 b D) (v : VacuumEquations Λ 0 b D)
    {x : ℝ} (hx : x ∈ Global.J) :
    D.g11 (back b x) = D.gamma (back b x) *
        (2 * centre Λ b D + 2*Λ*D.gamma (back b x) +
          deriv D.determinant (back b x)*deriv D.gamma (back b x) +
          D.determinant (back b x)*deriv (deriv D.gamma) (back b x)) := by
  have hp := half_pos r.interval_nonempty
  have reg := regular r
  have vac := vacuum r.interval_nonempty v
  have p := (parameters hl r v).1
  obtain ⟨c,q,u⟩ := base reg vac
  obtain ⟨_,_,_,e,_⟩ := PositiveProfiles.profile hl reg p.warp q u
  have pc : c = centre Λ b D := by
    have eq := (e 0 (by norm_num)).symm.trans (p.radial 0 (by norm_num))
    linarith
  have he := u x hx
  have eg : deriv (resize b D).gamma = fun y => half b * deriv D.gamma (back b y) :=
    funext (deriv_back b D.gamma)
  rw [pc,det_deriv_change r.interval_nonempty,det_change,eg,deriv_const_mul_field,deriv_back] at he
  simp only [resize,Function.comp_apply] at he
  rw [he]
  field_simp

def speed (k : Track a d) (t : ℝ) := k.raw.density t / half k.raw.b
def angles (g : Gauge k Λ) (u : Vec) := rod k.raw.b (g.M⁻¹ *ᵥ u)
def charge (g : Gauge k Λ) := centre Λ k.raw.b (change g.M g.i.data)

variable (g : Gauge k Λ) (ht : t ∈ Ioo 0 k.L)
include g ht

theorem point :
    index k t ∈ Global.J ∧ back k.raw.b (index k t) = k.raw.volume t := by
  have h := (Distance.chart g.i.geometry).inside ht
  have hp := half_pos g.regular.interval_nonempty
  have h2 : k.raw.volume t / half k.raw.b < 2 := by
    rw [div_lt_iff₀ hp]
    unfold half
    linarith [h.2]
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold index
    linarith [div_pos h.1 hp]
  · unfold index
    linarith
  unfold back index
  field_simp
  ring

theorem speed_law :
    HasDerivAt (index k) (speed k t) t ∧ 0 < speed k t ∧
      (profile g).determinant (index k t) = speed k t ^ 2 := by
  have hs := g.i.geometry.positive_density ht
  have hp := half_pos g.regular.interval_nonempty
  refine ⟨((g.i.geometry.dvolume ht).div_const _).sub_const _,div_pos hs hp,?_⟩
  simp only [profile,det_change]
  rw [(point g ht).2,Polar.determinant g.orientation,
    show g.i.data = g.i.geometry.data from rfl,
    ← (Distance.chart g.i.geometry).sq_density ht]
  unfold speed
  field_simp

theorem angular_pull (u : Vec) :
    (profile g).axisNormSquared (angles g u) (index k t) =
      dotProduct u (k.raw.H.gram t *ᵥ u) ∧
    dotProduct (angles g u) ((profile g).hAngular (index k t)) =
      dotProduct u (k.raw.beta t) := by
  have l := Distance.chart g.i.geometry
  have h := (point g ht).2
  constructor
  · rw [profile,angles,norm_change g.regular.interval_nonempty,Function.comp_apply,h,
      Polar.norm,Polar.multiply g.orientation,OrbitData.axisNormSquared,
      l.gram t (Ioo_subset_Icc_self ht)]
    rfl
  have hg := (half_pos g.regular.interval_nonempty).ne'
  let z := g.M⁻¹ *ᵥ u
  have e : dotProduct z (g.Mᵀ *ᵥ k.raw.beta t) = dotProduct u (k.raw.beta t) := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,show g.M *ᵥ z = u from
      Polar.multiply g.orientation u]
  rw [← e,l.form t (Ioo_subset_Icc_self ht),
    ← g.angular _ (Ioo_subset_Icc_self (l.inside ht))]
  simp only [dotProduct,Fin.sum_univ_two,profile,angles,rod,hAngular_change,h]
  simp [factor,z]
  field_simp

theorem radial_pull : (profile g).hRadial (index k t) * speed k t = k.raw.radial t := by
  have hp := (half_pos g.regular.interval_nonempty).ne'
  simp only [profile,hRadial_change]
  rw [(point g ht).2,← g.i.geometry.radial_pull ht]
  change half k.raw.b * g.i.geometry.data.hRadial (k.raw.volume t) * speed k t = _
  unfold speed
  field_simp

theorem scalar_pull (hl : 0 < Λ) :
    Distance.coefficient Λ k.raw t =
      (profile g).g11 (index k t) / (profile g).gamma (index k t)^2 -
        charge g / (profile g).gamma (index k t) := by
  have l := Distance.chart g.i.geometry
  have hx := l.inside ht
  have hg : g.i.data.gamma (k.raw.volume t) ≠ 0 := (g.i.geometry.gamma_pos _).ne'
  have eq := normalized_base hl g.regular g.vacuum (point g ht).1
  rw [(point g ht).2,Polar.determinant g.orientation,
    show (change g.M g.i.data).gamma = g.i.data.gamma from rfl] at eq
  have hd : deriv g.i.data.hRadial (k.raw.volume t) =
      (-deriv (deriv g.i.data.gamma) (k.raw.volume t) * g.i.data.gamma (k.raw.volume t) -
      -deriv g.i.data.gamma (k.raw.volume t)*deriv g.i.data.gamma (k.raw.volume t)) /
        (g.i.data.gamma (k.raw.volume t))^2 :=
    (((dif2 l.regular.smooth_gamma hx).neg).div (dif l.regular.smooth_gamma hx) hg).deriv
  rw [l.coefficient_law ht,Section.split_coefficient l.regular hx,
    Section.angular_norm l.regular hx (g.constant _ hx),show g.i.geometry.data = g.i.data from rfl,hd]
  change _ = (change g.M g.i.data).g11 (back k.raw.b (index k t)) /
    g.i.data.gamma (back k.raw.b (index k t))^2 -
    charge g / g.i.data.gamma (back k.raw.b (index k t))
  rw [(point g ht).2,eq]
  unfold charge OrbitData.hRadial
  field_simp
  ring

#print axioms normalized_base
#print axioms speed_law
#print axioms angular_pull
#print axioms radial_pull
#print axioms scalar_pull
end PC3461.PositiveGlobal
end
