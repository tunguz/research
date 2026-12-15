import EvansEinsteinEquivalence
import EvansJoinedField
import EvansJoinedSmooth

/-! Apply the constraint and displacement theorems to the certified
determinant crossing. No conditions on the endpoints or on a trial
family are inputs to the existence proof. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans
open Symbol

theorem physical_matching :
    ∃ s : Rate, s.val ∈ Ioo lo hi ∧ Matched (w s) (innerPlane s) (outerPlane s) := by
  obtain ⟨σ,hσ,v,hv,hz⟩ := Pack.radial_crossing
  let s : Rate := ⟨σ,Ioo_subset_Icc_self hσ⟩
  exact ⟨s,hσ,matched_of_kernel (σ := σ) (exact_plane_constraints .inner s)
    (exact_plane_constraints .outer s) (physical_transverse .inner s)
    (physical_transverse .outer s) hv hz⟩

structure GrowingField (s : Rate) (a b g : Amplitude) : Prop where
  in_bracket : s.val ∈ Ioo lo hi
  inner_ne : a ≠ 0
  outer_ne : b ≠ 0
  matched : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0
  inner_class : ∀ h, innerPlane s *ᵥ a ≠ Junction.gauge (w s) *ᵥ h
  outer_class : ∀ h, outerPlane s *ᵥ b ≠ Junction.gauge (w s) *ᵥ h
  vacuum : ∀ τ (p : Domain), p.w = w s → kerrEquation (joinedField s a b g) τ p
  smooth : ∀ i j, ContDiffOn ℝ ∞
    (fun x => joinedField s a b g (x 0) (chartPoint s x) i j) chartInterior
  nonzero : ∀ δ : ℝ, 0 < δ → ∃ p : Domain, p.r < δ ∧ p.m = 1/2 ∧ p.w = w s ∧
    ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ joinedField s a b g 0 p i.castSucc j.castSucc ≠ 0
  growth : ∀ T p, joinedField s a b g (Kerr.ω * T) p =
      Real.exp (s.val * T) • joinedField s a b g 0 p
  inner : ∀ τ (p : Domain), p.r ≤ 1 →
    joinedField s a b g τ p = (response .inner s a τ p).field
  outer : ∀ τ (p : Domain), p.w = w s → 1 ≤ p.r → ∀ i j,
    joinedField s a b g τ p i j =
      -(response .outer s b τ p).field i j - lie (displacement (w s) g) τ p i j
  horizon_limit : ∀ i, Tendsto
    (fun y => joinedJet s a b g y (Fin.castAdd 10 i) / radialEnvelope .inner s y)
    (𝓝[>] 0) (𝓝 (innerSeed a i))
  infinity_limit : ∀ i, Tendsto (fun y : ℝ => y^2 * physicalSum .outer s b y i) atTop
    (𝓝 (Pack.flatten (Infinity.seed (w s) b) i))
  no_vector : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ F : Geometry.Vector δ,
    ¬ F.realizes (w s) (joinedResponse s a b g)

theorem verified_field : ∃ (s : Rate) (a b g : Amplitude), GrowingField s a b g := by
  obtain ⟨s,hs,a,b,g,ha,hb,hmatch,hx,hy⟩ := physical_matching
  refine ⟨s,a,b,g,hs,ha,hb,hmatch,hx,hy,?_,joinedField_smooth hmatch,
    fun _ hd => joinedField_nonzero hmatch ha hd,field_time s a b g,joined_inner hmatch,
    joined_outer hmatch,?_,physicalSum_infinity s b,fun _ hd => joinedResponse_no_vector hmatch ha hd⟩
  · exact fun τ p hw => (kerr_equation_iff _ τ p).mpr (joined_field_equation hmatch τ p hw)
  · intro i
    apply (physicalSum_leading s a i).congr'
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with y hy
    rw [joinedJet_inner hmatch hy.2]

def radialProfile (s : Rate) (a b g : Amplitude) (y : ℝ) (i : Fin 10) :=
  joinedJet s a b g y (Fin.castAdd 10 i)

theorem GrowingField.profile_smooth {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g) :
    ContDiffOn ℝ ∞ (radialProfile s a b g) (Ioi 0) :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mp (joinedJet_smooth h.matched) (Fin.castAdd 10 i)

theorem joined_harmonic (s : Rate) (a b g : Amplitude) :
    joinedField s a b g = harmonicField (w s) (radialProfile s a b g) := by
  funext τ p
  ext i j
  simp only [joinedField,Symbol.radialField,Symbol.solution,Symbol.Response.field,Symbol.Response.weigh,Matrix.of_apply]
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [harmonicField,Matrix.of_apply,top,Fin.append_left,Fin.append_right,
    Function2.v_zero,Scalar.val_zero,zero_mul,Finset.sum_const_zero,add_zero,driver,radialProfile]

#print axioms physical_matching
#print axioms verified_field
#print axioms GrowingField.profile_smooth
#print axioms joined_harmonic
end PC3461.Evans
