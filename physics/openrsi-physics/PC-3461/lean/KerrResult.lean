import KerrLimit
import ThroatAtlas

/- Physical Kerr--AdS extremal throats are exactly the affine solutions.
The equivalence is isometric on a full Gaussian-null patch, or on an
open neighborhood of one complete compact leaf. Arbitrary real changes
of angle coordinates are accounted for before taking cyclic quotients. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Kerr
open Global

namespace Horizon
variable (p : Horizon)
theorem centered (x : ℝ) : Norm.Frame.φ (-1) 1 x = x := by
  unfold Norm.Frame.φ Norm.Frame.α
  ring

theorem profiles : Matches p p.frame.space.K p.frame.space.G p.frame.space.P p.frame.space.Q := by
  refine ⟨?_,fun x _ => ?_,fun x _ => ?_,fun x hx => ?_⟩
  · change (-p.Λ)^3*|p.k|^2/p.c^6 = _
    rw [sq_abs]
    rfl
  · change -p.Λ*p.G (Norm.Frame.φ (-1) 1 x)/p.c = _
    rw [centered]
    rfl
  · change -p.Λ*p.P (Norm.Frame.φ (-1) 1 x)/p.c^2 = _
    rw [centered]
    rfl
  change (Norm.Frame.α (-1) 1)^2*(PositiveReduction.Q p.data (Norm.Frame.φ (-1) 1 x)/p.c) = _
  rw [centered,p.qeq hx,show Norm.Frame.α (-1) 1 = 1 by norm_num [Norm.Frame.α],one_pow,one_mul]
  rfl

theorem match_iff {a : Space} :
    Matches p a.K a.G a.P a.Q ↔ a.K = p.frame.space.K ∧
      Same 1 a.G a.P a.Q p.frame.space.G p.frame.space.P p.frame.space.Q := by
  obtain ⟨t,g,r,s⟩ := p.profiles
  constructor
  · rintro ⟨k,f,h,l⟩
    refine ⟨k.trans t.symm,fun x hx => ?_⟩
    rw [one_mul]
    exact ⟨(g hx).trans (f hx).symm,(r hx).trans (h hx).symm,(s hx).trans (l hx).symm⟩
  rintro ⟨k,h⟩
  simp only [Same,one_mul] at h
  exact ⟨k.trans t,fun x hx => (h x hx).1.symm.trans (g hx),
    fun x hx => (h x hx).2.1.symm.trans (r hx),fun x hx => (h x hx).2.2.symm.trans (s hx)⟩
end Horizon

variable {m n : ℕ} [NeZero m] [NeZero n] {Λ : ℝ} {a : Space}

theorem necessary (fa : Full a) (ha : Twisted a) (p : Horizon)
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {φ : Spacetime q ≃ₜ Spacetime w}
    (e : Atlas.Preserves a p.frame.space q w φ) :
    ∃ μ s : ℝ, EqOn a.G (G μ s) I := by
  obtain ⟨_,_,u,hu,h,_⟩ :=
    (Atlas.classification q w fa p.frame.full ha p.frame.twisted).mp ⟨φ,e⟩
  obtain ⟨μ,s,d⟩ := p.affine
  refine ⟨μ,s*u,fun x hx => ?_⟩
  have ht : u*x ∈ I := by
    rcases sq_eq_one_iff.mp hu with rfl|rfl <;> constructor <;> linarith [hx.1,hx.2]
  rw [← (h x hx).1,p.profiles.2.1 ht,d ht,G,G]
  ring

theorem isometric (hl : Λ < 0) (fa : Full a) (ha : Twisted a) (q : (ZMod n)ˣ) :
    (∃ μ s : ℝ, EqOn a.G (G μ s) I) ↔
      ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Spacetime q ≃ₜ Spacetime q,
        Atlas.Preserves a p.frame.space q q φ := by
  constructor
  · intro h
    obtain ⟨p,e,f⟩ := (comparison hl a.model).mp h
    obtain ⟨k,s⟩ := (p.match_iff (a:=a)).mp f
    exact ⟨p,e,(Atlas.classification q q fa p.frame.full ha p.frame.twisted).mpr
      ⟨rfl,k,1,by norm_num,s,by norm_num [swap]⟩⟩
  rintro ⟨p,_,φ,h⟩
  exact necessary fa ha p (φ:=φ) h

theorem compact_leaf (hl : Λ < 0) (fa : Full a) (ha : Twisted a) (q : (ZMod n)ˣ) (X Y : ℝ) :
    (∃ μ s : ℝ, EqOn a.G (G μ s) I) ↔
      ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Throat.Map q q, Throat.Complete φ X Y ∧
        Throat.AtlasTest a p.frame.space φ := by
  rw [isometric hl fa ha q]
  exact exists_congr fun p => and_congr_right fun _ =>
    (Throat.atlas_existence q q X Y fa p.frame.full ha p.frame.twisted).symm

theorem exclude {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} (fa : Full a) (ha : Twisted a)
    (notAffine : ¬ ∃ μ s : ℝ, EqOn a.G (G μ s) I) (p : Horizon) (X Y : ℝ) :
    ¬ ∃ φ : Throat.Map q w, Throat.Complete φ X Y ∧ Throat.AtlasTest a p.frame.space φ := by
  rw [Throat.atlas_existence q w X Y fa p.frame.full ha p.frame.twisted]
  rintro ⟨φ,e⟩
  exact notAffine (necessary fa ha p (φ:=φ) e)

#print axioms Horizon.profiles
#print axioms Horizon.match_iff
#print axioms necessary
#print axioms isometric
#print axioms compact_leaf
#print axioms exclude
end PC3461.Kerr
end
