import CatalogConstruction

/- The three classification maps are bijections on the isometry classes themselves. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

open Original PC3461.Field
variable {Λ : ℝ}

section
variable {α β : Type*} (r : α → α → Prop) (s : Setoid β)
    (f : α → β) (test : ∀ a b, r a b ↔ s.r (f a) (f b))

abbrev relation (e : ∀ a b, r a b ↔ s.r (f a) (f b)) : Setoid α :=
  ⟨r,fun a => (e a a).mpr (s.refl _),
    fun {a b} h => (e b a).mpr (s.symm ((e a b).mp h)),
    fun {a b c} h g => (e a c).mpr (s.trans ((e a b).mp h) ((e b c).mp g))⟩

def correspond (all : ∀ y, ∃ x, s.r (f x) y) :
    Quotient (relation r s f test) ≃ Quotient s := by
  let g : Quotient (relation r s f test) → Quotient s :=
    Quotient.lift (fun x => Quotient.mk s (f x)) fun x y h => Quotient.sound ((test x y).mp h)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn x ?_ y
    intro a z
    refine Quotient.inductionOn z ?_
    intro b h
    exact Quotient.sound ((test a b).mpr (Quotient.exact h))
  · intro y
    refine Quotient.inductionOn y ?_
    intro b
    obtain ⟨a,h⟩ := all b
    exact ⟨Quotient.mk _ a,Quotient.sound h⟩
end

variable (hl : Λ < 0)

abbrev horizons (hl : Λ < 0) :=
  relation Input.pair synchronized (fun X => X.code hl) (fun X Y => X.pair_iff Y hl)
abbrev metrics (hl : Λ < 0) :=
  relation Input.metric synchronized (fun X => X.code hl) (fun X Y => X.metric_iff Y hl)
abbrev patches (hl : Λ < 0) :=
  relation Input.patch unordered (fun X => (X.code hl).1) (fun X Y => X.patch_iff Y hl)

def horizonClasses : Quotient (horizons hl) ≃ Quotient synchronized :=
  correspond _ _ _ (fun X Y => X.pair_iff Y hl) (onto_entries hl)

def spacetimeClasses : Quotient (metrics hl) ≃ Quotient synchronized :=
  correspond _ _ _ (fun X Y => X.metric_iff Y hl) (onto_entries hl)

def localClasses : Quotient (patches hl) ≃ Quotient unordered :=
  correspond _ _ _ (fun X Y => X.patch_iff Y hl) (onto_points hl)

theorem representatives (X : Input Λ) :
    horizonClasses hl (Quotient.mk _ X) = Quotient.mk _ (X.code hl) ∧
    spacetimeClasses hl (Quotient.mk _ X) = Quotient.mk _ (X.code hl) ∧
    localClasses hl (Quotient.mk _ X) = Quotient.mk _ (X.code hl).1 :=
  ⟨rfl,rfl,rfl⟩

#print axioms correspond
#print axioms horizonClasses
#print axioms spacetimeClasses
#print axioms localClasses
#print axioms representatives
end PC3461.Catalog
end
