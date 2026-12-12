import AdSFamily
import AdSInverse
import AdSChart

/- Simultaneously invert the reciprocal time and endpoint positions.
The slope and the twist parameter are retained as additional coordinates. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSSection
open AdSResponse AdSOrbit AdSChart

abbrev Input := ℝ × Data
def observe (F : Input → Data) (u : Input) : Input :=
  ((F u).2.2.2 / (F u).2.2.1 ^ 2,(F u).1,(F u).2.1,u.2.2.2)

variable {a : Data} {F : Input → Data}

theorem origin (hg : 0 < a.1) (hp : 0 < a.2.1) (hk : 0 < a.2.2.1)
    (hr : Represents F a) :
    F (0,a) = (a.1,a.2.1,a.2.2.1,0) ∧ observe F (0,a) = (0,a) ∧
    deriv (fun y => (observe F (y,a)).1) 0 = a.2.2.1⁻¹ := by
  obtain ⟨G,P,Q,h⟩ := AdSEndpoint.existence hg hp hk a.2.2.2
  have e := hr G P Q h
  have z := e.self_of_nhds
  rw [h.g0,h.p0,h.slope,h.q0] at z
  refine ⟨z,by simp [observe,z],?_⟩
  have eq : (fun y => (observe F (y,a)).1) =ᶠ[𝓝 (0:ℝ)] τ Q := by
    filter_upwards [e] with y hy
    simp [observe,hy,τ]
  have n : deriv Q 0 ≠ 0 := h.slope ▸ hk.ne'
  rw [eq.deriv_eq]
  unfold τ
  rw [((h.aq.differentiableAt.hasDerivAt).fun_div
    (h.aq.deriv.differentiableAt.hasDerivAt.fun_pow 2) (pow_ne_zero _ n)).deriv]
  rw [h.q0,h.slope]
  field_simp
  ring

structure Section (F : Input → Data) (I : Input → Input) (a : Data) : Prop where
  forward : AnalyticAt ℝ (observe F) (0,a)
  inverse : AnalyticAt ℝ I (0,a)
  at_zero : I (0,a) = (0,a)
  left : ∀ᶠ p in 𝓝 (0,a), I (observe F p) = p
  right : ∀ᶠ p in 𝓝 (0,a), observe F (I p) = p

theorem invert (hg : 0 < a.1) (hp : 0 < a.2.1) (hk : 0 < a.2.2.1)
    (ha : AnalyticAt ℝ F (0,a)) (hr : ∀ᶠ y in 𝓝 a, Represents F y) :
    ∃ I, Section F I a := by
  obtain ⟨z,zero,d⟩ := origin hg hp hk hr.self_of_nhds
  have pos : ∀ᶠ y : Data in 𝓝 a, 0 < y.1 ∧ 0 < y.2.1 ∧ 0 < y.2.2.1 := by
    have op : IsOpen {y : Data | 0 < y.1 ∧ 0 < y.2.1 ∧ 0 < y.2.2.1} := by
      apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
      apply IsOpen.inter
      · exact isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      · exact isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact op.mem_nhds ⟨hg,hp,hk⟩
  have ez : ∀ᶠ y in 𝓝 a, observe F (0,y) = (0,y) := by
    filter_upwards [pos,hr] with y h r
    exact (origin h.1 h.2.1 h.2.2 r).2.1
  have ao : AnalyticAt ℝ (observe F) (0,a) := by
    have r := analyticAt_snd.comp (analyticAt_snd.comp ha)
    have t := analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd (𝕜 := ℝ) (p := ((0:ℝ),a))))
    exact ((analyticAt_snd.comp r).fun_div ((analyticAt_fst.comp r).fun_pow 2)
      (by simp [z,hk.ne'])).prod ((analyticAt_fst.comp ha).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp ha)).prod t))
  obtain ⟨I,ai,l,r⟩ := AdSInverse.invert ao ez (d.trans_ne (inv_ne_zero hk.ne'))
  exact ⟨I,ao,ai,by simpa only [zero] using l.self_of_nhds,l,r⟩

#print axioms origin
#print axioms invert
end PC3461.AdSSection
end
