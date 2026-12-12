import BridgeBuilt

/- Continuously identify the full original Gaussian null product with the normalized completion. The base radius has a position-dependent factor. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}
namespace Built
variable (o : Built k Λ)

def radius (y : Horizon o.u) := -Λ/o.p.space.G (radialCoord o.u y)

theorem valid (y : Horizon o.u) : radialCoord o.u y ∈ I := by
  obtain ⟨z,rfl⟩ := orbit_surj o.u y
  exact coord_mem z

theorem radius_pos (y : Horizon o.u) : 0 < o.radius y :=
  div_pos (neg_pos.mpr o.p.neg) (o.p.space.model.pg _ (o.valid _))

theorem radius_cont : Continuous o.radius := by
  have c : Continuous (radialCoord o.u) := continuous_quot_lift _ coord_cont
  exact continuous_const.div (o.p.space.model.cg.continuousOn.comp_continuous c o.valid)
    (fun y => (o.p.space.model.pg _ (o.valid y)).ne')

def homeo : (ℝ × ℝ × H) ≃ₜ Spacetime o.u where
  toFun x := (x.1,x.2.1*o.radius (o.φ x.2.2),o.φ x.2.2)
  invFun x := (x.1,x.2.1/o.radius x.2.2,o.φ.symm x.2.2)
  left_inv x := by simp [(o.radius_pos _).ne']
  right_inv x := by simp [div_mul_cancel₀ _ (o.radius_pos _).ne']
  continuous_toFun := by have := o.radius_cont; fun_prop
  continuous_invFun := continuous_fst.prodMk
    (((continuous_fst.comp continuous_snd).div
      (o.radius_cont.comp (continuous_snd.comp continuous_snd)) (fun _ => (o.radius_pos _).ne')).prodMk
      (o.φ.symm.continuous.comp (continuous_snd.comp continuous_snd)))

theorem scalar {t : ℝ} (ht : t ∈ Icc 0 k.L) (w : Torus) :
    radialCoord o.u (o.φ (w +ᵥ k.path t)) = index k t := by
  obtain ⟨y,rfl⟩ := Orbit.onto o.s.independent w
  rw [o.carried ht]
  exact Orbit.volume ⟨_,(o.at_time ht).1⟩ y

theorem radius_eq {t : ℝ} (ht : t ∈ Icc 0 k.L) (w : Torus) :
    o.radius (o.φ (w +ᵥ k.path t)) = o.p.c / o.g.i.data.gamma (k.raw.volume t) := by
  rw [radius,o.scalar ht]
  change -Λ/(-Λ*o.g.i.data.gamma (Norm.Frame.φ 0 _ (index k t))/o.p.c) = _
  rw [index,o.p.right]
  have h := o.p.neg.ne
  rw [div_div_eq_mul_div,mul_div_mul_left _ _ (neg_ne_zero.mpr h)]

end Built

#print axioms Built.valid
#print axioms Built.radius_pos
#print axioms Built.radius_cont
#print axioms Built.scalar
#print axioms Built.radius_eq
end PC3461.Bridge
end
