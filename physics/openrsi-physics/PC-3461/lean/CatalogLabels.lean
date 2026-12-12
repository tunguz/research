import CatalogOrbits

/- Exact global multiplicities for each local geometry and each fundamental group order. -/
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

def classAt (hl : Λ < 0) (X : Point) (q : (ZMod m)ˣ) : Quotient (metrics hl) :=
  (spacetimeClasses hl).symm (Quotient.mk synchronized (X,tag q))

def sector (hl : Λ < 0) (X : Point) (n : ℕ) [NeZero n] : Set (Quotient (metrics hl)) :=
  Set.range (classAt (m := n) hl X)

theorem in_sector (hl : Λ < 0) (Y : Input Λ) (X : Point) :
    Quotient.mk (metrics hl) Y ∈ sector hl X n ↔
      (Y.code hl).2.order = n ∧ unordered.r (Y.code hl).1 X := by
  constructor
  · rintro ⟨q,e⟩
    have b := congrArg (spacetimeClasses hl) e
    rw [classAt,Equiv.apply_symm_apply,(representatives hl Y).2.1] at b
    have j : synchronized.r (Y.code hl) (X,tag q) := Quotient.exact b.symm
    exact ⟨eq_order j,forget_label j⟩
  rintro ⟨e,h⟩
  have aux (c : Entry) (g : c.2.order=n) (a : unordered.r c.1 X) :
      ∃ q : (ZMod n)ˣ, synchronized.r c (X,tag q) := by
    obtain ⟨p,r,nz,w⟩ := c
    change r=n at g
    subst r
    change p=X ∨ p=X.flip at a
    rcases a with rfl|rfl
    · exact ⟨w,.inl rfl⟩
    · exact ⟨w⁻¹,.inr (Prod.ext rfl (by change tag w = tag (w⁻¹)⁻¹; rw [inv_inv]))⟩
  obtain ⟨q,t⟩ := aux (Y.code hl) e h
  refine ⟨q,(spacetimeClasses hl).injective ?_⟩
  rw [classAt,Equiv.apply_symm_apply,(representatives hl Y).2.1]
  exact Quotient.sound (synchronized.symm t)

theorem equality (hl : Λ < 0) (X : Point) (q w : (ZMod n)ˣ) :
    classAt hl X q = classAt hl X w ↔ q=w ∨ X=X.flip ∧ q=w⁻¹ := by
  rw [classAt,classAt,Equiv.apply_eq_iff_eq,Quotient.eq]
  change ((X,tag q) = (X,tag w) ∨ (X,tag q) = (X.flip,tag w⁻¹)) ↔ _
  simp [tag]

/-- Non-reflection-symmetric profiles give exactly Euler's totient classes. -/
theorem asymmetric (hl : Λ < 0) (X : Point) (u : X≠X.flip) :
    (sector hl X n).ncard = n.totient := by
  have a : Function.Injective (classAt (m:=n) hl X) :=
    fun q w h => ((equality hl X q w).mp h).resolve_right (fun g => u g.1)
  rw [sector,Set.ncard_range_of_injective a,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

/-- For a symmetric profile count fixed units once and all remaining
units in pairs. This includes orders one and two. -/
theorem symmetric (hl : Λ < 0) (X : Point) (u : X=X.flip) :
    2*(sector hl X n).ncard = n.totient + Nat.card {q : (ZMod n)ˣ // q^2=1} := by
  have a := count (classAt (m:=n) hl X) (fun q => q⁻¹) (fun _ => inv_inv _)
    (fun q w => by rw [equality,and_iff_right u])
  have k : (fun q : (ZMod n)ˣ => q⁻¹=q) = (fun q => q^2=1) := by
    ext q
    rw [sq,← inv_eq_iff_mul_eq_one]
  rw [ZMod.card_units_eq_totient,k] at a
  exact a

theorem fixed_iff (t : Twisted M) :
    point t = (point t).flip ↔ first M = last M :=
  (reverse_point t t).trans ((and_iff_right rfl).trans (reverse (M:=M) (N:=M) rfl))

#print axioms in_sector
#print axioms equality
#print axioms asymmetric
#print axioms symmetric
#print axioms fixed_iff
end PC3461.Catalog
end
