import AtlasInverse

/- An explicit linear diagonalization in every chart. In particular
the apparent degeneracy in polar coordinates produces no null direction
in the kernel at either axis. -/
open Set
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

def Lorentz (g : E → ℝ) : Prop :=
  ∃ (A B C D : ℝ) (F : E →ₗ[ℝ] E), 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
    Function.Bijective F ∧ ∀ z,
      g z = A * (-(v (F z))^2+(r (F z))^2) + B*(ξ (F z))^2 + C*(θ (F z))^2 + D*(η (F z))^2

theorem Lorentz.pull {g : E → ℝ} (h : Lorentz g) (f : E →ₗ[ℝ] E) (hf : Function.Bijective f) :
    Lorentz (fun z => g (f z)) := by
  obtain ⟨A,B,C,D,F,a,b,c,d,hF,e⟩ := h
  exact ⟨A,B,C,D,F.comp f,a,b,c,d,hF.comp hf,fun z => e (f z)⟩

def frame (R w k : ℝ) : E →ₗ[ℝ] E where
  toFun z := (v z-(r z-R^2*v z/2),v z+(r z-R^2*v z/2),
    ξ z,θ z,k*η z+w*θ z+R*v z)
  map_add' := by
    intro x y
    ext <;> simp <;> ring
  map_smul' := by
    intro t y
    ext <;> simp <;> ring

theorem frame_bij (R w : ℝ) {k : ℝ} (hk : k ≠ 0) : Function.Bijective (frame R w k) := by
  have inj : Function.Injective (frame R w k) := by
    intro z y h
    change (_,_,_,_,_) = (_,_,_,_,_) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨p,q,dx,dθ,it⟩ := h
    have dv : v z = v y := by linarith
    rw [dv,dθ,add_left_inj,add_left_inj,mul_right_inj' hk] at it
    rw [dv] at p
    exact coords dv (by linarith) dx dθ it
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

def perm : E →ₗ[ℝ] E where
  toFun z := (v z,r z,ξ z,η z,θ z)
  map_add' := by intro z w; rfl
  map_smul' := by intro t z; rfl

theorem perm_bij : Function.Bijective perm := Function.Involutive.bijective (fun _ => rfl)

variable {a : Space} {s : ℝ} {x : E}

theorem regular_signature (fa : Full a) (hx : x ∈ band) :
    Lorentz (fun z => a.chart.g x z z) := by
  have hg := a.model.pg _ (Ioo_subset_Icc_self hx)
  have hp := a.model.pp _ (Ioo_subset_Icc_self hx)
  have hq := a.model.pq _ hx
  refine ⟨a.G (X x)/2,a.G (X x)/a.Q (X x),a.Q (X x)/(a.G (X x)*a.P (X x)),a.P (X x),
    (frame (r x) (a.ω (X x)) 1).comp perm,by positivity,div_pos hg hq,
    div_pos hq (mul_pos hg hp),hp,(frame_bij _ _ one_ne_zero).comp perm_bij,?_⟩
  intro z
  have e := Disk.square fa hx (v z) (r z) (ξ z) ![θ z,η z]
  change a.chart.g x z z = Disk.warped _ _ _ _ _ _ _ at e
  change a.chart.g x z z = _
  rw [e]
  change _ = _ * (-(v z-(r z-(r x)^2*v z/2))^2+(v z+(r z-(r x)^2*v z/2))^2)
    + _*(ξ z)^2 + _*(η z)^2 + _*(1*θ z+a.ω (X x)*η z+r x*v z)^2
  simp only [Disk.warped,Disk.rest,Disk.shear,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem axis_signature (d : Disk.Form) (h : d.Good) (R : ℝ) :
    Lorentz (fun z => d.spacetime 0 (vel z) R (v z) (r z)) := by
  have hp := div_pos (mul_pos (by norm_num : (0:ℝ)<4) h.g) h.slope
  have hk := mul_ne_zero h.b.ne' (sub_ne_zero.mpr h.distinct)
  refine ⟨d.G 0/2,d.radial 0,d.radial 0,d.P 0,frame R 0 (d.B*(d.W 0-d.other)),
    div_pos h.g (by norm_num),hp,hp,h.p,frame_bij _ _ hk,?_⟩
  intro z
  change d.spacetime 0 (ξ z,θ z,η z) R (v z) (r z) =
    _ * (-(v z-(r z-R^2*v z/2))^2+(v z+(r z-R^2*v z/2))^2) + _*(ξ z)^2 +
      _*(θ z)^2 + _*(d.B*(d.W 0-d.other)*η z+0*θ z+R*v z)^2
  simp [Disk.Form.spacetime,Disk.Form.block,Disk.Form.eta,Disk.t,Disk.j,Disk.norm2]
  ring

theorem Filling.signature (d : Filling a s) (fa : Full a) (ha : Twisted a) (hs : s^2=1)
    (hx : x ∈ dom) : Lorentz (d.field x) := by
  by_cases h : plane x = 0
  · unfold Filling.field
    simpa [h,Disk.t] using axis_signature d.data d.good (r x)
  have hz := (positive_iff _).mpr h
  have hc := Disk.slit hz
  have hi := reg_band a hs (Disk.cart (plane x)).arg 0 hx hz
  have hb := dreg_bij ha hs 0 hx hz hc
  rw [funext (d.regular fa hs 0 hx hz hc)]
  exact (regular_signature fa hi).pull (D (reg a s (Disk.cart (plane x)).arg 0) x).toLinearMap hb

#print axioms regular_signature
#print axioms axis_signature
#print axioms Filling.signature
end PC3461.Atlas
end
