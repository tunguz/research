import CatalogAttachment

/- The number of connected global branches above a connected local branch depends on reversal of the entire component. No fixed point of the reversal on that component is required. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {n : ℕ} [NeZero n]


def branch (S : Set Point) (X : Point) (q : (ZMod n)ˣ) :=
  connectedComponentIn (totalPart S) (totalClass (X,tag q))

def above (S : Set Point) (X : Point) (n : ℕ) [NeZero n] := Set.range (branch (n:=n) S X)

variable {S : Set Point} (s : ∀ Y, Y.flip ∈ S ↔ Y ∈ S) {X : Point} (p : X ∈ S)
include s p

theorem exhaust (Y : Point) (q : (ZMod n)ˣ) :
    localClass Y ∈ connectedComponentIn (localPart S) (localClass X) ↔
    ∃ U ∈ above S X n, totalClass (Y,tag q) ∈ U := by
  rw [local_component s p]
  constructor
  · rintro (a|a)
    · exact ⟨_,mem_range_self q,(total_component s p Y _ (tag q)).mpr (.inl ⟨a,rfl⟩)⟩
    exact ⟨_,mem_range_self q⁻¹,(total_component s p Y _ (tag q)).mpr (.inr ⟨a,rfl⟩)⟩
  rintro ⟨_,⟨w,rfl⟩,u⟩
  exact ((total_component s p Y (tag w) (tag q)).mp u).imp And.left And.left

theorem branch_eq (q w : (ZMod n)ˣ) :
    branch S X q = branch S X w ↔ q=w ∨ X.flip ∈ connectedComponentIn S X ∧ q=w⁻¹ := by
  have l : totalClass (X,tag w) ∈ branch S X w := mem_connectedComponentIn
    (mem_image_of_mem totalClass (show (X,tag w) ∈ labelled S from p))
  have a : branch S X q = branch S X w ↔ totalClass (X,tag w) ∈ branch S X q :=
    ⟨fun e => e.symm ▸ l,fun e => connectedComponentIn_eq e⟩
  rw [a,branch,total_component s p]
  change (_ ∧ tag w=tag q ∨ _ ∧ tag w⁻¹=tag q) ↔ _
  simp [mem_connectedComponentIn p,tag,eq_comm]

theorem paired (h : X.flip ∉ connectedComponentIn S X) : (above S X n).ncard = n.totient := by
  have a : Function.Injective (branch (n:=n) S X) :=
    fun q w e => ((branch_eq s p q w).mp e).resolve_right (fun d => h d.1)
  rw [above,Set.ncard_range_of_injective a,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

theorem stable (h : X.flip ∈ connectedComponentIn S X) :
    2*(above S X n).ncard = n.totient + Nat.card {q : (ZMod n)ˣ // q^2=1} := by
  have a := count (branch (n:=n) S X) (fun q => q⁻¹) (fun _ => inv_inv _)
    (fun q w => by rw [branch_eq s p,and_iff_right h])
  have k : (fun q : (ZMod n)ˣ => q⁻¹=q) = (fun q => q^2=1) := by
    ext q
    rw [sq,← inv_eq_iff_mul_eq_one]
  rw [ZMod.card_units_eq_totient,k] at a
  exact a

#print axioms exhaust
#print axioms branch_eq
#print axioms paired
#print axioms stable
end PC3461.Catalog
end
