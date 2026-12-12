import NegativeClassification
import GlobalResolution

/- The unit-slope shooting data and the length-two profiles determine one another. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

def first (M : Space) : ℝ × ℝ := (M.G (-1), M.P (-1))
def last (M : Space) : ℝ × ℝ := (M.G 1, M.P 1)

theorem ends (t : Twisted M) : Opposite M.K (first M) (last M) := by
  obtain ⟨h,hs⟩ := NegativeNormalization.unitSlope M.model
  refine ⟨t.pos,_,_,_,_,h,hs,?_,?_⟩
  · simp [first]
  · simp [last,mul_div_cancel_left₀ _ (inv_pos.mpr M.model.la).ne']

theorem admissible (t : Twisted M) : Admissible (first M).1 (first M).2 M.K := by
  obtain ⟨hk,r,G,P,W,h,hs,e,_⟩ := ends t
  exact ⟨hk,r,G,P,W,h,congrArg Prod.fst e,congrArg Prod.snd e,hs⟩

theorem models : Admissible g p K ↔
    ∃ M : Space, Full M ∧ Twisted M ∧ M.K = K ∧ first M = (g,p) := by
  constructor
  · rintro ⟨hk,r,G,P,Q,h,a,b,_⟩
    have hr := h.ordered
    let φ := fun x : ℝ => (x+1)/(2/r)
    have e : φ (-1) = 0 := by simp [φ]
    have d : φ 1 = r := by dsimp [φ]; field_simp; ring
    obtain ⟨h',_⟩ := NegativeNormalization.reparametrize h (φ := φ)
      (show 0 < 2/r by positivity) (by unfold φ; fun_prop)
      (fun x => ((hasDerivAt_id' x).add_const 1).div_const (2/r)) e d
    obtain ⟨om,_,f,t⟩ := Global.realize h' hk
    exact ⟨_,f,t,rfl,by change (G (φ (-1)),P (φ (-1))) = _; rw [e,a,b]⟩
  · rintro ⟨M,_,t,rfl,e⟩
    have h := admissible t
    rwa [e] at h

/-- Equal data at one end fix even the slope in coordinates of length two. -/
theorem end_unique (a : Model K G P Q) (b : Model K H R S)
    (g₁ : G (-1) = H (-1)) (p₁ : P (-1) = R (-1)) :
    EqOn G H I ∧ EqOn P R I ∧ EqOn Q S I := by
  obtain ⟨u,us⟩ := NegativeNormalization.unitSlope a
  obtain ⟨v,vs⟩ := NegativeNormalization.unitSlope b
  have h := (Negative.unique u v (us.trans vs.symm) (by simpa using g₁)
    (by simpa using p₁)).1
  have hh : derivWithin Q I (-1) = derivWithin S I (-1) := by
    apply inv_injective
    exact mul_right_cancel₀ (show (1:ℝ)-(-1) ≠ 0 by norm_num) h
  exact (Negative.unique a b hh g₁ p₁).2

theorem direct (k : M.K = N.K) :
    Same 1 M.G M.P M.Q N.G N.P N.Q ↔ first M = first N := by
  constructor
  · intro h
    have e := h (-1) (left_mem_Icc.mpr M.model.ordered.le)
    rw [one_mul] at e
    exact Prod.ext e.1.symm e.2.1.symm
  intro h
  obtain ⟨a,b,c⟩ := end_unique (show Model N.K M.G M.P M.Q by rw [← k]; exact M.model)
    N.model (congrArg Prod.fst h) (congrArg Prod.snd h)
  intro x hx
  rw [one_mul]
  exact ⟨(a hx).symm,(b hx).symm,(c hx).symm⟩

theorem reverse (k : M.K = N.K) :
    Same (-1) M.G M.P M.Q N.G N.P N.Q ↔ first M = last N := by
  constructor
  · intro h
    have e := h (-1) (left_mem_Icc.mpr M.model.ordered.le)
    rw [neg_one_mul,neg_neg] at e
    exact Prod.ext e.1.symm e.2.1.symm
  intro h
  obtain ⟨a,b,c⟩ := end_unique (show Model N.K M.G M.P M.Q by rw [← k]; exact M.model)
    (NegativeReversal.reflect N.model).1 (by simpa [first,last] using congrArg Prod.fst h)
    (by simpa [first,last] using congrArg Prod.snd h)
  intro x hx
  simpa using And.intro (a hx).symm (And.intro (b hx).symm (c hx).symm)

#print axioms ends
#print axioms admissible
#print axioms models
#print axioms end_unique
#print axioms direct
#print axioms reverse
end PC3461.Catalog
end
