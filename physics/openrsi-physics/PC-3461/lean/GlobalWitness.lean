import PairLocal
import NormSpace

/- The fixed-point counterexample, now with the spacetime and horizon
geometry. The comparisons below apply to arbitrary affine normalized
targets, including constant warp factors, on arbitrarily small patches. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Witness
open Global AdSGeometry

variable {a b : Space} {m n : ℕ} [NeZero m] [NeZero n] {u : ℝ}

def LinearWarp (b : Space) := ∃ g d : ℝ, EqOn b.G (fun t => g+d*t) I
def IncreasingSecond (a : Space) := ∀ t ∈ J, 0 < iteratedDeriv 3 a.G t

theorem exists_solution :
    ∃ a : Space, Full a ∧ Twisted a ∧ RegularSphericalData (-1) 1 a.data ∧
      VacuumEquations (-1) (-1) 1 a.data ∧ IncreasingSecond a := by
  obtain ⟨G,Q,⟨P,om,_,_,_,_,_,_,_,_,_,r,v⟩,pos,_⟩ := NonKerr.obstructed_solution
  obtain ⟨p⟩ := Norm.exists_frame (by norm_num) r v
  refine ⟨p.space,p.full,p.twisted,p.twisted.regular,
    vacuum_of_flow (p.space.model.interior (Real.sq_sqrt p.twisted.pos.le) p.twisted.law),?_⟩
  have e : p.space.G = fun x => p.c⁻¹ * G x := by
    funext x
    change -(-1:ℝ)*G (Norm.Frame.φ (-1) 1 x)/p.c = _
    norm_num [Norm.Frame.φ,Norm.Frame.α]
    ring_nf
  intro t ht
  rw [e,iteratedDeriv_const_mul_field]
  exact mul_pos (inv_pos.mpr p.pc) (pos t ht)

theorem IncreasingSecond.excludes (h : IncreasingSecond a) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q b.G b.P b.Q) (l : LinearWarp b) : False := by
  obtain ⟨g,d,eq⟩ := l
  apply (h 0 (by norm_num)).ne'
  apply affine_third_zero (show (0:ℝ) ∈ J by norm_num)
  refine ⟨g,d*u,?_⟩
  intro t ht
  have mem : u*t ∈ I := by
    rcases sq_eq_one_iff.mp sg with e|e <;> rw [e] <;> constructor <;> linarith [ht.1,ht.2]
  rw [← (same t ht).1,eq mem]
  ring

theorem IncreasingSecond.orientation (h : IncreasingSecond a) (sg : u^2 = 1)
    (same : Same u a.G a.P a.Q a.G a.P a.Q) : u = 1 := by
  rcases sq_eq_one_iff.mp sg with e|e
  · exact e
  subst u
  have eq : (fun x => a.G (-x)) =ᶠ[𝓝 0] a.G := by
    filter_upwards [Icc_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)]
      with y hy
    simpa using (same y hy).1
  have e := eq.iteratedDeriv_eq 3
  rw [iteratedDeriv_comp_neg,neg_zero,smul_eq_mul] at e
  linarith [h 0 (by norm_num)]

theorem IncreasingSecond.no_patch (h : IncreasingSecond a) (ha : Twisted a)
    (l : LinearWarp b) {s : Set E} {f : E → E} (iso : PatchIso a b s f) : False := by
  obtain ⟨_,_,sg,same,_⟩ := rigid iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  exact h.excludes sg same l

theorem IncreasingSecond.no_horizon (h : IncreasingSecond a)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (l : LinearWarp b) {x : Pair.T} {f : Pair.T → Pair.T} (iso : Pair.Local a b f x) : False := by
  obtain ⟨_,_,sg,same⟩ := iso.profiles fa fb ha hb
  exact h.excludes sg same l

theorem IncreasingSecond.no_quotients (h : IncreasingSecond a)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (l : LinearWarp b) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) :
    (¬ ∃ φ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a b q w φ) ∧
    (¬ ∃ φ : Horizon q ≃ₜ Horizon w, Pair.Preserves a b q w φ) := by
  rw [Pair.isometry_iff q w fa fb ha hb,Atlas.classification q w fa fb ha hb,and_self]
  rintro ⟨_,_,_,sg,same,_⟩
  exact h.excludes sg same l

theorem IncreasingSecond.labels (h : IncreasingSecond a) (fa : Full a) (ha : Twisted a)
    (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) :
    ((∃ φ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a a q w φ) ↔ m = n ∧ HEq w q) ∧
    ((∃ φ : Horizon q ≃ₜ Horizon w, Pair.Preserves a a q w φ) ↔ m = n ∧ HEq w q) := by
  rw [Pair.isometry_iff q w fa fa ha ha,Atlas.classification q w fa fa ha ha,and_self]
  constructor
  · rintro ⟨hn,_,u,sg,same,e⟩
    have hu := h.orientation sg same
    exact ⟨hn,by simpa [hu,swap,show (1:ℝ) ≠ -1 by norm_num] using e⟩
  rintro ⟨hn,e⟩
  exact ⟨hn,rfl,1,by norm_num,fun x _ => by simp,by simpa [swap,show (1:ℝ) ≠ -1 by norm_num] using e⟩

#print axioms exists_solution
#print axioms IncreasingSecond.excludes
#print axioms IncreasingSecond.orientation
#print axioms IncreasingSecond.no_patch
#print axioms IncreasingSecond.no_horizon
#print axioms IncreasingSecond.no_quotients
#print axioms IncreasingSecond.labels
end PC3461.Witness
end
