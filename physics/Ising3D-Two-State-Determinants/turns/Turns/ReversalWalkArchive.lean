import Turns.ReversalWalkWeights
import Turns.ReversalWalkBits
import Turns.ReversalWalkCube

/-!
# Reading and certifying the ternary trace archive

A sparse list is projected with a separate algorithm from the matrix walk.
The directions at lengths divisible by three are divided by three in the
cyclic index group, so that Frobenius returns the root projection.
-/
namespace Turns.Reversal.Packed
open MvPolynomial Poles

def signed (c : ℕ) : Pair :=
  if c%3 = 0 then (0,0) else if c%3 = 1 then (1,0) else neg (1,0)

def oneTerm (m : ℕ) (w : Weights) (x : ℕ) : Pair :=
  shift m (bucket m w x) (signed (x/1099511627776))

def archive (m : ℕ) (w : Weights) : List ℕ → Pair
  | [] => (0,0)
  | x::xs => add (oneTerm m w x) (archive m w xs)

theorem decode_signed (m c : ℕ) [NeZero m] : decode m (signed c) = (c : Cyclic m) := by
  have mod : ((c%3:ℕ) : Cyclic m) = c := by
    simpa only [map_natCast] using congrArg
      (AddMonoidAlgebra.singleZeroRingHom : ZMod 3 →+* Cyclic m) (ZMod.natCast_mod c 3)
  have val : (2 : Cyclic m) = -1 := by
    simpa only [map_ofNat,map_neg,map_one] using congrArg
      (AddMonoidAlgebra.singleZeroRingHom : ZMod 3 →+* Cyclic m) (show (2:ZMod 3) = -1 by decide)
  rw [← mod]
  obtain h|h|h : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
  all_goals simp [signed,h,val]

set_option maxHeartbeats 1000000 in
theorem project_mono (m : ℕ) (w : Weights) (a b r d e g h i c : ℕ) :
    project m w (Finite.mono a b r d e g h i c) =
    AddMonoidAlgebra.single (indexAt m w a b r d e g h i c : ZMod m) 1 * (c : Cyclic m) := by
  rw [mul_comm _ (c : Cyclic m)]
  simp only [Finite.mono, map_mul, map_pow, map_natCast, project, eval₂Hom_X',
    variableAt, indexAt, ZMod.natCast_mod, AddMonoidAlgebra.single_pow, one_pow, mul_assoc]
  simp only [AddMonoidAlgebra.single_mul_single,one_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    add_assoc]

theorem decode_term (m : ℕ) (w : Weights) [NeZero m] (x : ℕ) :
    decode m (oneTerm m w x) = project m w (Finite.decode Finite.mono x) := by
  rw [oneTerm,decode_shift,decode_signed]
  exact (project_mono _ _ _ _ _ _ _ _ _ _ _).symm

theorem decode_archive (m : ℕ) (w : Weights) [NeZero m] (xs : List ℕ) :
    decode m (archive m w xs) = project m w (Finite.polynomial xs) := by
  induction xs with
  | nil => rw [archive,decode_zero]; exact (map_zero _).symm
  | cons x xs ih =>
    rw [archive,decode_add,decode_term,ih]
    exact (map_add _ _ _).symm

def inverse (m k : ℕ) : ℕ := if k = 1 then 1 else (1 + m * (if m % 3 = 1 then 2 else 1)) / 3

def twist (m k : ℕ) (w : Weights) : Weights := fun i => (inverse m k * w i) % m

theorem twisted (m k : ℕ) (w : Weights) (hk : k = 1 ∨ k = 3)
    (hi : k * inverse m k ≡ 1 [MOD m]) (p : Poles.Poly) :
    project m (twist m k w) (p ^ k) = project m w p := by
  have hw (i : Fin 8) : variableAt m (twist m k w) i ^ k = variableAt m w i := by
    have he : ((k:ℕ):ZMod m) * (inverse m k : ZMod m) = 1 := by
      rw [← Nat.cast_mul,← Nat.cast_one (R := ZMod m),ZMod.natCast_eq_natCast_iff]
      exact hi
    rw [variableAt, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, twist, ZMod.natCast_mod,
      Nat.cast_mul, ← mul_assoc, he, one_mul]
    rfl
  rcases hk with rfl|rfl
  · rw [pow_one]
    simp only [pow_one] at hw
    unfold project
    rw [funext hw]
  · have he : (project m (twist m 3 w)).comp (frobenius Poles.Poly 3) = project m w := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply,frobenius_def, ← map_pow C,ZMod.pow_card]
        simp [project]
      · intro i
        rw [RingHom.comp_apply,frobenius_def,map_pow,project,project,
          eval₂Hom_X',eval₂Hom_X',hw]
    exact DFunLike.congr_fun he p

theorem verified_row {m n : ℕ} [NeZero m] {w : ℕ → Weights} {xs : List ℕ}
    (hn : active n) (hw : IsWeightedHomogeneous weight (row rootedRows n) (n / Residue.rootExponent n))
    (hx : IsWeightedHomogeneous weight (Finite.polynomial xs) (n / Residue.rootExponent n))
    (hs : Separating (support (n / Residue.rootExponent n)) m w)
    (hi : Residue.rootExponent n * inverse m (Residue.rootExponent n) ≡ 1 [MOD m])
    (test : ∀ j, j < 3 →
      project m (twist m (Residue.rootExponent n) (w j))
        (MvPolynomial.map (Int.castRingHom (ZMod 3)) (if n = 18 then dividedRow else reduced n)) =
      decode m (archive m (w j) xs)) :
    row rootedRows n = Finite.polynomial xs := by
  have hu : n / Residue.rootExponent n ≤ 30 := (Nat.div_le_self _ _).trans hn.2.1
  have hk : Residue.rootExponent n = 1 ∨ Residue.rootExponent n = 3 := by
    unfold Residue.rootExponent
    split <;> simp
  apply sub_eq_zero.mp
  apply projection_zero (support_complete (hw.sub hx) hu) hs
  intro j hj
  have hv := test j hj
  rw [← decoded.roots n hn,twisted _ _ _ hk hi,decode_archive] at hv
  rw [map_sub,hv,sub_self]

end Turns.Reversal.Packed

