import Turns.ReversalMixedWalkRec
import Turns.ReversalMixedForms

/-!
# Verifier of the five mixed initial forms

Every entry in a certificate is an integer times K^a ρ^b ℓ^c.  The verifier
checks equality with the recurrence at a packing point, as well as exponent,
coefficient and residue bounds.  The associated polynomials are reconstructed
over an arbitrary commutative ring.
-/
namespace Turns.ReversalMixed.Walks

abbrev Term := ℕ × ℕ × ℕ × ℤ

def target (n : ℕ) : List Term :=
  match n with
  | 2 => [(2,2,0,-2),(0,3,1,2),(0,2,2,2)]
  | 3 => [(0,3,3,2)]
  | 4 => [(4,4,0,-2),(0,8,0,-2),(0,7,1,-2)]
  | 5 => [(4,6,0,-2),(4,5,1,-2),(2,8,0,2),(2,5,3,2),(0,10,0,2),(0,9,1,2),(0,6,4,-2),(0,5,5,-2)]
  | 7 => [(6,8,0,2),(6,7,1,2),(4,10,0,-2),(4,7,3,-2)]
  | _ => []

def mass : List Term → ℤ
  | [] => 0
  | (_,_,_,d)::l => |d| + mass l

def pack : List Term → ℤ
  | [] => 0
  | (i,j,k,d)::l => d * base^(code i j k) + pack l

def degreeOK (t : Term) : Bool :=
  let (i,j,k,_) := t
  decide (i ≤ 14 ∧ j ≤ 14 ∧ k ≤ 7)

def remOK (n : ℕ) (t : Term) : Bool :=
  let (i,j,k,d) := t
  decide (n ≤ j ∧ 2*n ≤ i+j+k ∧ (2*n < i+j+k ∨ 3 ∣ d))

def ok (j : Bool) (n : ℕ) (l : List Term) : Bool :=
  let p := input j
  let r := root p n
  (r.q == 0) && (close p r == pack (target n) + pack l) &&
    (target n).all degreeOK && l.all degreeOK && l.all (remOK n) &&
    decide (mass (target n) + mass l ≤ 2^180)

abbrev Certificate (j : Bool) (n : ℕ) (l : List Term) : Prop := ok j n l = true

variable {R : Type*} [CommRing R]
def evaluate (x y z : R) : List Term → R
  | [] => 0
  | (i,j,k,d)::l => d * (x^i * y^j * z^k) + evaluate x y z l

def halfIndex (n : ℕ) := n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7

lemma target_eq (x y z : R) {n : ℕ} (hn : halfIndex n) :
    evaluate x y z (target n) = 2*y^n*A n x y z := by
  rcases hn with rfl|rfl|rfl|rfl|rfl <;> norm_num [evaluate,target,A] <;> ring

lemma good_list (x y z : R) {l : List Term} (hl : l.all degreeOK = true) :
    Good x y z 14 (mass l) (pack l) (evaluate x y z l) := by
  induction l with
  | nil => exact .zero _ _ (by decide)
  | cons t l ih =>
    rcases t with ⟨i,j,k,d⟩
    rw [List.all_cons,Bool.and_eq_true] at hl
    have h : i ≤ 14 ∧ j ≤ 14 ∧ k ≤ 7 := of_decide_eq_true hl.1
    exact (Good.mono (d:=14) i j k d (by omega) (by omega) (by omega) le_rfl).add (ih hl.2)

theorem checked {j : Bool} {n : ℕ} {l : List Term} (hc : Certificate j n l)
    (hn : halfIndex n) (x y z : R) :
    (root (params j x y z) n).q = 0 ∧
    row j n x y z = 2*y^n*A n x y z + evaluate x y z l := by
  simp only [Certificate,ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hq,he⟩,ht⟩,hl⟩,_⟩,hb⟩ := hc
  have h₁ : ((2*n-1 : ℕ) : ℤ) + 1 ≤ 14 := by unfold halfIndex at hn; omega
  have h₂ : (4096:ℤ)^(2*n-1+1) ≤ 2^168 := by
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have hv : Valid x y z (input j) (params j x y z) := valid_params _
  have hs := Stable.recurrence hv (2*n-1) (origin+1) 0
  constructor
  · exact hs.q.exact_zero (by omega) (lt_of_le_of_lt h₂ (by decide)) hq
  have hd := ((Stable.finish hv hs).widen 14 h₁).sub ((good_list x y z ht).add (good_list x y z hl))
  have h := hd.exact_zero le_rfl (by unfold base; omega) (sub_eq_zero.mpr he)
  rw [target_eq _ _ _ hn] at h
  exact sub_eq_zero.mp h

variable {k : Type*} [Field k] [CharP k 3] (φ : R →+* k)
lemma remainder (χ x y z : R) (hχ : φ χ = 0) (n : ℕ) {l : List Term}
    (hr : l.all (remOK n) = true) :
    ∃ w : R, evaluate (χ*x) (χ*y) (χ*z) l = (χ*y)^n * χ^n * w ∧ φ w = 0 := by
  induction l with
  | nil => exact ⟨0, by simp [evaluate]⟩
  | cons t l ih =>
    rcases t with ⟨i,j,m,d⟩
    rw [List.all_cons,Bool.and_eq_true] at hr
    have h : n ≤ j ∧ 2*n ≤ i+j+m ∧ (2*n < i+j+m ∨ 3 ∣ d) := of_decide_eq_true hr.1
    obtain ⟨w,hw,hw₀⟩ := ih hr.2
    refine ⟨(d:R)*χ^(i+j+m-2*n)*x^i*y^(j-n)*z^m+w, ?_, ?_⟩
    · rw [evaluate,hw, mul_add]
      congr 1
      calc
        _ = (d:R) * χ^(i+j+m) * x^i * y^j * z^m := by ring
        _ = _ := by
          nth_rw 1 [show i+j+m = 2*n+(i+j+m-2*n) by omega]
          rw [show y^j = y^n * y^(j-n) by rw [← pow_add,Nat.add_sub_of_le h.1]]
          ring
    · simp only [map_add,hw₀,add_zero,map_mul,map_pow,hχ,map_intCast]
      rcases h.2.2 with hg|⟨e,rfl⟩
      · rw [zero_pow (by omega : i+j+m-2*n ≠ 0)]
        simp
      · rw [Int.cast_mul,Int.cast_ofNat,show (3:k) = 0 by simpa using CharP.cast_eq_zero k 3]
        simp

theorem form {j : Bool} {n : ℕ} {l : List Term} (hc : Certificate j n l)
    (hn : halfIndex n) (χ x y z : R) (hχ : φ χ = 0) :
    ∃ w : R, row j n (χ*x) (χ*y) (χ*z) = (χ*y)^n * χ^n * w ∧
      φ w = 2*A n (φ x) (φ y) (φ z) := by
  have he := (checked hc hn (χ*x) (χ*y) (χ*z)).2
  simp only [Certificate,ok,Bool.and_eq_true] at hc
  obtain ⟨w,hw,h0⟩ := remainder φ χ x y z hχ n hc.1.2
  refine ⟨2*A n x y z+w, ?_, ?_⟩
  · rw [he,hw,A_scale]
    ring
  · simp only [map_add,map_mul,map_ofNat,map_A,h0,add_zero]

end Turns.ReversalMixed.Walks
