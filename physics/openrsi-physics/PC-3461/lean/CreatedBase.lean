import OriginalEinstein
import SourcePairIndividual

/- Unnormalizing a model on its prescribed lens quotient. The
potential and the radial conversion are globally defined scalars. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Created
open Global LensTorus
variable {n : ℕ} [NeZero n] {Λ : ℝ} (M : Space) (q : (ZMod n)ˣ)

def radius (Λ : ℝ) (M : Space) (q : (ZMod n)ˣ) (p : Horizon q) :=
  -Λ / M.G (radialCoord q p)

def potential (Λ : ℝ) (M : Space) (q : (ZMod n)ˣ) (p : Horizon q) :=
  -Λ * ((M.P (radialCoord q p)-M.G (radialCoord q p))/(M.G (radialCoord q p))^2)

theorem valid (p : Horizon q) : radialCoord q p ∈ I := by
  obtain ⟨z,rfl⟩ := orbit_surj q p
  exact coord_mem z

theorem continuous (Λ : ℝ) (M : Space) (q : (ZMod n)ˣ) : Continuous (potential Λ M q) := by
  have c : Continuous (radialCoord q) := continuous_quot_lift _ coord_cont
  have g := M.model.cg.continuousOn.comp_continuous c (valid q)
  have p := M.model.cp.continuousOn.comp_continuous c (valid q)
  exact continuous_const.mul ((p.sub g).div (g.pow 2)
    (fun z => pow_ne_zero _ (M.model.pg _ (valid q z)).ne'))

theorem radius_cont (Λ : ℝ) (M : Space) (q : (ZMod n)ˣ) : Continuous (radius Λ M q) := by
  have c : Continuous (radialCoord q) := continuous_quot_lift _ coord_cont
  exact continuous_const.div (M.model.cg.continuousOn.comp_continuous c (valid q))
    (fun z => (M.model.pg _ (valid q z)).ne')

theorem pos (hl : Λ < 0) (M : Space) (q : (ZMod n)ˣ) (z : Horizon q) :
    0 < radius Λ M q z := div_pos (neg_pos.mpr hl) (M.model.pg _ (valid q _))

def homeo (hl : Λ < 0) (M : Space) (q : (ZMod n)ˣ) :
    Original.Body (Horizon q) ≃ₜ Spacetime q where
  toFun x := (x.1,x.2.1*radius Λ M q x.2.2,x.2.2)
  invFun x := (x.1,x.2.1/radius Λ M q x.2.2,x.2.2)
  left_inv x := by simp [(pos hl M q _).ne']
  right_inv x := by simp [div_mul_cancel₀ _ (pos hl M q _).ne']
  continuous_toFun := by have := radius_cont Λ M q; fun_prop
  continuous_invFun := continuous_fst.prodMk
    (((continuous_fst.comp continuous_snd).div
      ((radius_cont Λ M q).comp (continuous_snd.comp continuous_snd)) (fun _ => (pos hl M q _).ne')).prodMk
      (continuous_snd.comp continuous_snd))

#print axioms continuous
#print axioms homeo
end PC3461.Created
end
