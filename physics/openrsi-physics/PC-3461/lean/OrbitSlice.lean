import OrbitOrder

/- Geometric inputs for an abstract orbit interval. The transversal
meets each orbit exactly once. The only nontrivial stabilizers are
the two indicated primitive circles. No quotient presentation or
preferred label is part of these hypotheses. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global

abbrev Segment := ↥Global.I
abbrev Cylinder := Segment × Torus

structure Diagram (P Q : Rod) (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  prim₁ : IsCoprime P.1 P.2
  prim₂ : IsCoprime Q.1 Q.2
  path : Segment → H
  cont : Continuous path
  meets : ∀ y : H, ∃ x, ∃ t : Torus, t +ᵥ path x = y
  separates : ∀ x y, ∀ t : Torus, t +ᵥ path x = path y → x = y
  interior : ∀ x : Segment, x.val ∈ J → ∀ t : Torus, t +ᵥ path x = path x → t = 0
  left : ∀ x : Segment, x.val = -1 → ∀ t : Torus, t +ᵥ path x = path x ↔ ∃ s, circle P s = t
  right : ∀ x : Segment, x.val = 1 → ∀ t : Torus, t +ᵥ path x = path x ↔ ∃ s, circle Q s = t

structure Slice (P Q : Rod) (H : Type*) [TopologicalSpace H] [AddAction Torus H]
    extends Diagram P Q H where
  independent : det P Q ≠ 0

def collapse (x : Segment) (t : Torus) :=
  (x.val ≠ -1 → t.1=0) ∧ (x.val ≠ 1 → t.2=0)

namespace Slice
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {P Q : Rod} (h : Slice P Q H)

def sweep (z : Cylinder) := turns P Q z.2 +ᵥ h.path z.1

theorem surj : Function.Surjective h.sweep := by
  intro y
  obtain ⟨x,t,rfl⟩ := h.meets y
  obtain ⟨u,rfl⟩ := onto h.independent t
  exact ⟨(x,u),rfl⟩

theorem continuous [ContinuousVAdd Torus H] : Continuous h.sweep :=
  ((turns_cont P Q).comp continuous_snd).vadd (h.cont.comp continuous_fst)

theorem stabilizer (x : Segment) (t : Torus) : t +ᵥ h.path x = h.path x ↔
    ∃ d : Torus, collapse x d ∧ turns P Q d = t := by
  by_cases hl : x.val = -1
  · rw [h.left x hl]
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨(s,0),⟨fun n => (n hl).elim,fun _ => rfl⟩,by simp [turns,circle]⟩
    rintro ⟨⟨s,r⟩,c,rfl⟩
    have e : r=0 := c.2 (by rw [hl]; norm_num)
    exact ⟨s,by simp [turns,circle,e]⟩
  by_cases hr : x.val = 1
  · rw [h.right x hr]
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨(0,s),⟨fun _ => rfl,fun n => (n hr).elim⟩,by simp [turns,circle]⟩
    rintro ⟨⟨s,r⟩,c,rfl⟩
    have e : s=0 := c.1 (by rw [hr]; norm_num)
    exact ⟨r,by simp [turns,circle,e]⟩
  have hi : x.val ∈ J := ⟨x.property.1.lt_of_ne (Ne.symm hl),x.property.2.lt_of_ne hr⟩
  constructor
  · intro e
    exact ⟨0,⟨fun _ => rfl,fun _ => rfl⟩,(map_zero _).trans (h.interior x hi t e).symm⟩
  rintro ⟨d,c,rfl⟩
  have e : d=0 := Prod.ext (c.1 hl) (c.2 hr)
  rw [e,map_zero,zero_vadd]

theorem same {x y : Segment} {s t : Torus} :
    h.sweep (x,s) = h.sweep (y,t) ↔ x=y ∧
      ∃ d ∈ (turns P Q).ker, collapse x (d+s-t) := by
  have e : h.sweep (x,s) = h.sweep (y,t) ↔
      turns P Q (s-t) +ᵥ h.path x = h.path y := by
    rw [map_sub,sub_eq_neg_add,add_vadd]
    exact (neg_vadd_eq_iff).symm
  rw [e]
  constructor
  · intro he
    obtain rfl := h.separates _ _ _ he
    obtain ⟨u,hu,eu⟩ := (h.stabilizer x _).mp he
    refine ⟨rfl,u-(s-t),?_,?_⟩
    · change turns P Q (u-(s-t)) = 0
      rw [map_sub,eu,sub_self]
    rwa [show u-(s-t)+s-t = u by abel]
  rintro ⟨rfl,d,hd,c⟩
  apply (h.stabilizer x _).mpr
  change turns P Q d = 0 at hd
  exact ⟨_,c,by rw [map_sub,map_add,hd,zero_add,map_sub]⟩

#print axioms stabilizer
#print axioms same
end Slice
end PC3461.Orbit
end
