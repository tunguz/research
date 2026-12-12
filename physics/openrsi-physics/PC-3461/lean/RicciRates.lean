import RicciData

/- Logarithmic-derivative rules and twist acceleration in the normalized scalar system. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global

def Rate (F : ℝ → ℝ) (z u U : ℝ) :=
  ∃ f : ℝ → ℝ, f z = u ∧ HasDerivAt f U z ∧ ∀ᶠ y in 𝓝 z, HasDerivAt F (F y*f y) y

variable {F G : ℝ → ℝ} {z u v U V : ℝ}

theorem Rate.first (h : Rate F z u U) : deriv F z = F z*u := by
  obtain ⟨_,rfl,_,e⟩ := h
  exact e.self_of_nhds.deriv

theorem Rate.second (h : Rate F z u U) : deriv (deriv F) z = F z*(u^2+U) := by
  obtain ⟨f,rfl,d,e⟩ := h
  have eq : deriv F =ᶠ[𝓝 z] fun y => F y*f y := e.mono fun _ hy => hy.deriv
  rw [eq.deriv_eq,(e.self_of_nhds.fun_mul d).deriv]
  ring

theorem Rate.div (h : Rate F z u U) (g : Rate G z v V) (hg : G z ≠ 0) :
    Rate (fun x => F x/G x) z (u-v) (U-V) := by
  obtain ⟨f,rfl,d,e⟩ := h
  obtain ⟨k,rfl,c,b⟩ := g
  refine ⟨_,rfl,d.fun_sub c,?_⟩
  filter_upwards [e,b,b.self_of_nhds.continuousAt.eventually_ne hg] with y hy dy ny
  refine (hy.fun_div dy ny).congr_deriv ?_
  field_simp

variable {a : Space}

def twist (a : Space) (z : ℝ) := Real.sqrt a.K/(a.G z*a.P z^2)
theorem twist_acc (h : Twisted a) (hz : z ∈ J) :
    deriv (deriv a.ω) z = -(deriv a.G z/a.G z+2*(deriv a.P z/a.P z))*deriv a.ω z := by
  have flow := a.model.interior (Real.sq_sqrt h.pos.le) h.law
  have g := flow.posG _ hz
  have p := flow.posP _ hz
  have eq : deriv a.ω =ᶠ[𝓝 z] twist a :=
    (isOpen_Ioo.eventually_mem hz).mono fun _ hy => (h.law _ hy).deriv
  rw [eq.deriv_eq,eq.self_of_nhds,twist]
  have d := (flow.dG _ hz).fun_mul ((flow.dP _ hz).fun_pow 2)
  have e := (hasDerivAt_const z (Real.sqrt a.K)).fun_div d (mul_pos g (pow_pos p 2)).ne'
  change deriv (fun t => Real.sqrt a.K/(a.G t*a.P t^2)) _ = _
  rw [e.deriv]
  field_simp
  ring

#print axioms Rate.second
#print axioms Rate.div
#print axioms twist_acc
end PC3461.Ricci
end
