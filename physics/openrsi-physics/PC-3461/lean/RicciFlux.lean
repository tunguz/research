import RicciOnShell
import RicciRates
import RicciScalars

/- The normalized scalar equations imply all the identities required
by the coordinate curvature calculation. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global ProfileData
variable {a : Space} {x : E}

theorem equations (h : Twisted a) (hx : x ∈ band) :
    ∃ u v w U V W : ℝ, Equations ((fields a).values x) u v w U V W := by
  let z := ξ x
  have hz : z ∈ J := hx
  have s := a.model.interior (Real.sq_sqrt h.pos.le) h.law
  have g := s.posG _ hz
  have p := s.posP _ hz
  have q := s.posQ _ hz
  have cg := s.du _ hz
  have cp := s.dv _ hz
  have cq := (s.dR _ hz).fun_div (s.dQ _ hz) q.ne'
  let u := deriv a.G z / a.G z
  let v := deriv a.P z / a.P z
  let w := deriv a.Q z / a.Q z
  let U := OrbitFlow.U (-1) 1 (a.G z) (a.P z) (a.Q z) (deriv a.Q z) u
  let V := OrbitFlow.V (-1) (Real.sqrt a.K) (a.G z) (a.P z) (a.Q z) (deriv a.Q z) v
  let W := ((-2*1-6*(-1)*a.G z)*a.Q z-deriv a.Q z*deriv a.Q z)/(a.Q z)^2
  have rg : Rate a.G z u U :=
    ⟨_,rfl,cg,(isOpen_Ioo.eventually_mem hz).mono (fun _ hy => s.dG _ hy)⟩
  have rp : Rate a.P z v V :=
    ⟨_,rfl,cp,(isOpen_Ioo.eventually_mem hz).mono (fun _ hy => s.dP _ hy)⟩
  have rq : Rate a.Q z w W := by
    refine ⟨_,rfl,cq,?_⟩
    filter_upwards [isOpen_Ioo.eventually_mem hz] with y hy
    have eq := s.posQ _ hy
    refine (s.dQ _ hy).congr_deriv ?_
    field_simp
  have ra := rg.div rq q.ne'
  have rb := (rq.div rg g.ne').div rp p.ne'
  refine ⟨u,v,w,U,V,W,?_⟩
  constructor
  · change a.Q z/a.G z/a.P z = 1/(a.G z/a.Q z*a.P z)
    field_simp
  · exact rg.first
  · exact rp.first
  · exact ra.first
  · exact rb.first
  · exact rg.second
  · exact rp.second
  · rw [add_sub_assoc]
    exact ra.second
  · rw [show (w-u-v)^2+W-U-V = (w-u-v)^2+(W-U-V) by ring]
    exact rb.second
  · exact twist_acc h hz
  · change U = (a.P z/a.G z-2+2*a.G z)*(a.G z/a.Q z)/a.G z-w*u
    unfold U OrbitFlow.U w
    field_simp
    ring
  · change V = (a.G z*a.P z^2*deriv a.ω z^2-a.P z/a.G z+2*a.G z)*(a.G z/a.Q z)/a.G z-w*v
    rw [(h.law _ hz).deriv]
    unfold V OrbitFlow.V w
    field_simp
    ring
  · change W = (6*a.G z-2)*(a.G z/a.Q z)/a.G z-w^2
    unfold W w
    field_simp
    ring
  change w*(2*u+v)-(u^2+u*v+v^2) =
    (a.P z/a.G z+a.G z*a.P z^2*deriv a.ω z^2+6*a.G z-4)*(a.G z/a.Q z)/a.G z
  have ez : OrbitFlow.energy (-1) 1 (Real.sqrt a.K) (a.G z) (a.P z) (a.Q z)
      (deriv a.Q z) u v = 0 := s.energy_zero hz
  unfold OrbitFlow.energy at ez
  rw [(h.law _ hz).deriv]
  unfold w
  field_simp at ez ⊢
  linear_combination ez

#print axioms equations
end PC3461.Ricci
end
