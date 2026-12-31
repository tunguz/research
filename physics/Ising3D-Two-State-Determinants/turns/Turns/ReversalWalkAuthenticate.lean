import Turns.ReversalWalkPackDP
import Turns.ReversalWalkTransfer18
import Turns.ReversalWalkArchive

/-! # The verified comparison between a walk and an archived polynomial -/
namespace Turns.Reversal.Packed
open MvPolynomial Poles

theorem project_ordinary (m : ℕ) [NeZero m] (w : Weights) {n : ℕ} (hn : active n) :
    project m w (MvPolynomial.map (Int.castRingHom (ZMod 3)) (Poles.reduced n)) =
      decode m (DP m w (n/2)) := by
  have hp : 0 < n/2 := by unfold active at hn; omega
  have he := Nat.mul_div_cancel' hn.2.2
  have ht := transferred (point m w) hp (he.le.trans hn.2.1)
  rw [he] at ht
  rw [decode_DP,ht,project,eval₂Hom_map_hom]
  rw [RingHom.ext_int (AddMonoidAlgebra.singleZeroRingHom.comp (Int.castRingHom (ZMod 3)))
    (Int.castRingHom (Cyclic m))]
  rfl

theorem row_weight {n : ℕ} (hn : active n) :
    IsWeightedHomogeneous weight (row rootedRows n) (n / Residue.rootExponent n) := by
  by_cases h : n = 18
  · subst n
    have hh : IsWeightedHomogeneous weight (row rootedRows 18 ^ 3) 18 := by
      change IsWeightedHomogeneous weight (row rootedRows 18 ^ Residue.rootExponent 18) 18
      rw [decoded.roots 18 hn, ite_eq_left rfl]
      intro d hd
      exact insert_homogeneous U_homogeneous (mem_support_iff.mp <|
        support_map_subset _ _ (mem_support_iff.mpr hd))
    rw [← map_frobenius_expand, Subsingleton.elim (frobenius (ZMod 3) 3) (RingHom.id _),
      MvPolynomial.map_id] at hh
    intro d hd
    have hdd := hh (d := 3 • d) (by rwa [coeff_expand_smul _ (by decide)])
    rw [map_nsmul,smul_eq_mul] at hdd
    rw [show Residue.rootExponent 18 = 3 by decide]
    omega
  · exact decoded.homogeneous n hn h

def run (n m : ℕ) (w : Weights) : Pair :=
  if n = 18 then packed18 m w else DP m w (n/2)

def agrees (n m : ℕ) (w : Weights) (xs : List ℕ) : Prop :=
  run n m (twist m (Residue.rootExponent n) w) = archive m w xs

theorem ordinary_test {m n k l : ℕ} {w : Weights} {xs : List ℕ}
    (hn : n ≠ 18) (hk : Residue.rootExponent n = k) (hl : n/2 = l)
    (ht : DP m (twist m k w) l = archive m w xs) : agrees n m w xs := by
  unfold agrees run
  rw [ite_eq_right hn,hk,hl]
  exact ht

theorem divided_test {m : ℕ} {w : Weights} {xs : List ℕ}
    (ht : packed18 m (twist m 3 w) = archive m w xs) : agrees 18 m w xs := by
  unfold agrees run
  rw [ite_eq_left rfl, show Residue.rootExponent 18 = 3 by decide]
  exact ht

theorem authenticate {n m : ℕ} {w : ℕ → Weights} {xs : List ℕ}
    (hn : active n)
    (hx : IsWeightedHomogeneous weight (Finite.polynomial xs) (n / Residue.rootExponent n))
    (hs : Separating (support (n / Residue.rootExponent n)) m w)
    (hm : m ≠ 0)
    (hi : Residue.rootExponent n * inverse m (Residue.rootExponent n) ≡ 1 [MOD m])
    (h₀ : agrees n m (w 0) xs) (h₁ : agrees n m (w 1) xs) (h₂ : agrees n m (w 2) xs) :
    row rootedRows n = Finite.polynomial xs := by
  let _ : NeZero m := ⟨hm⟩
  apply verified_row hn (row_weight hn) hx hs hi
  intro j hj
  have he : agrees n m (w j) xs := by
    obtain rfl|rfl|rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact h₀
    · exact h₁
    · exact h₂
  unfold agrees run at he
  split
  next h =>
    rw [ite_eq_left h] at he
    rw [project_dividedRow, he]
  next h =>
    rw [ite_eq_right h] at he
    rw [project_ordinary m _ hn, he]

end Turns.Reversal.Packed

