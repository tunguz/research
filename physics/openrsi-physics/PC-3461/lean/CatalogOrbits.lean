import CatalogFamily

/- An elementary finite-fiber count for the quotient by simultaneous axis exchange. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

open scoped Classical
open Finset

/-- Finite count for a map whose fibers are the orbits of an involution. -/
theorem count {α β : Type*} [Fintype α] (f : α → β) (j : α → α)
    (ij : Function.Involutive j) (h : ∀ x y, f x = f y ↔ x=y ∨ x=j y) :
    2*(Set.range f).ncard = Fintype.card α + Nat.card {x // j x=x} := by
  let s := Finset.univ.image f
  have he : Set.range f = (s : Set β) := by ext x; simp [s]
  let t := Finset.univ.filter (fun x => j x=x)
  have m : MapsTo f (Finset.univ : Finset α) (s : Set β) :=
    fun _ hx => Finset.mem_image_of_mem _ hx
  have n : MapsTo f (t : Set α) (s : Set β) := fun x _ => m (mem_univ x)
  have e : Nat.card {x // j x=x} = t.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [he,Set.ncard_coe_finset,e,← Finset.card_univ,Finset.card_eq_sum_card_fiberwise m,
    Finset.card_eq_sum_card_fiberwise n,← Finset.sum_add_distrib,mul_comm]
  calc
    _ = ∑ _ ∈ s, (2 : ℕ) := by simp
    _ = _ := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      have a : Finset.univ.filter (fun z => f z=f x) = {x,j x} := by
        ext z
        simp [h]
      rw [a]
      by_cases k : j x=x
      · have b : t.filter (fun z => f z=f x) = {x} := by
          ext z
          simp [t,h,k]
          rintro rfl
          exact k
        simp [b,k]
      have b : t.filter (fun z => f z=f x) = ∅ := by
        ext z
        simp [t,h]
        intro p
        constructor <;> rintro rfl
        exact k p
        exact k ((ij x).symm.trans p).symm
      rw [b,Finset.card_eq_two.mpr ⟨x,j x,Ne.symm k,rfl⟩]
      simp

#print axioms count
end PC3461.Catalog
end
