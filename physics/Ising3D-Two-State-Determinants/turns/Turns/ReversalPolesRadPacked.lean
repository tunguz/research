import Turns.ReversalPolesRadSix
import Turns.ReversalPolesChartPack

/-!
# Packed verification of the six radical certificates

The large products in the certificates can also be checked by the binary
lane method. The degree and packing bounds are part of the data. An incorrect
bound can cause rejection, but cannot make an invalid reduction pass.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad.Packed

structure Bounds where
  exponents : Exp
  width : ℕ
  size : ℕ

def test (b : Bounds) := Kronecker.check b.exponents b.width b.size

def pairs (G : Base) (c : Cofactors) : Kronecker.Pairs :=
  c.map fun t => (atRow G t.1, t.2)

theorem pairs_eq (G : Base) (c : Cofactors) :
    Kronecker.products (pairs G c) = comb G c := by
  induction c with
  | nil => rfl
  | cons t c ih => exact congrArg (mul (atRow G t.1) t.2 ++ ·) ih

abbrev Rules := List (Chain × Cofactors × Bounds)

def derive (G : Base) : Rules → Base
  | [] => G
  | (v,_,_)::ds => derive (v::G) ds

def verify (G : Base) : Rules → Bool
  | [] => true
  | (v,c,b)::ds => test b v (pairs G c) && verify (v::G) ds

theorem derive_valid {J : Ideal Poly} {G : Base} (hG : Valid J G) {ds : Rules}
    (h : verify G ds = true) : Valid J (derive G ds) := by
  induction ds generalizing G with
  | nil => exact hG
  | cons t ds ih =>
    obtain ⟨v,c,b⟩ := t
    simp only [verify, Bool.and_eq_true] at h
    refine ih ?_ h.2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [Kronecker.checked h.1, pairs_eq]
      exact comb_mem hG _
    · exact hG _ ht

structure Reduction extends Rad.Reduction where
  b₁ : Bounds
  b₂ : Bounds
  b₃ : Bounds

def verifyCube (G : Base) (q : Chain) (c : Reduction) : Bool :=
  test c.b₁ (cube q) ((c.u,one) :: pairs G c.first) &&
  test c.b₂ (cube c.u) ((c.v,one) :: pairs G c.second) &&
  test c.b₃ (cube c.v) (pairs G c.third)

private theorem cube_step {J : Ideal Poly} {G : Base} {u v : Chain} {c : Cofactors}
    {b : Bounds} (hG : Valid J G)
    (h : test b (cube u) ((v,one) :: pairs G c) = true) :
    Ideal.Quotient.mk J (ev u) ^ 3 = Ideal.Quotient.mk J (ev v) := by
  have ht : ev one = 1 := by simp [one,ev,evTerm,term]
  have he := Kronecker.checked h
  change ev (cube u) = ev (mul v one ++ Kronecker.products (pairs G c)) at he
  rw [pairs_eq, ev_append, ev_mul, ht, mul_one] at he
  rw [← map_pow, ← ev_cube, he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (comb_mem hG c),
    add_zero]

theorem verifyCube_sound {J : Ideal Poly} {G : Base} (hG : Valid J G)
    {q : Chain} {c : Reduction} (h : verifyCube G q c = true) :
    ev q ^ 27 ∈ J := by
  simp only [verifyCube, Bool.and_eq_true] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, show (27 : ℕ) = 3*3*3 from rfl,
    pow_mul, pow_mul, cube_step hG h.1.1, cube_step hG h.1.2, ← map_pow, ← ev_cube,
    Kronecker.checked h.2, pairs_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact comb_mem hG _

def checkMany (G : Base) : Base → List Reduction → Bool
  | [], [] => true
  | q :: qs, c :: cs => verifyCube G q c && checkMany G qs cs
  | _, _ => false

theorem many_valid {J : Ideal Poly} {G : Base} (hG : Valid J G)
    {qs : Base} {cs : List Reduction} (hc : checkMany G qs cs = true) :
    Valid (pull J) qs := by
  induction qs generalizing cs with
  | nil => simp [Valid]
  | cons q qs ih =>
    cases cs with
    | nil => simp [checkMany] at hc
    | cons c cs =>
      simp only [checkMany, Bool.and_eq_true] at hc
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact pull_iff.mpr (verifyCube_sound hG hc.1)
      · exact ih hc.2 t ht

theorem check_six {J : Ideal Poly} {G : Base} {ds : Rules} {cs : List Reduction}
    (hG : Valid J G) (hd : verify G ds = true) (hc : checkMany (derive G ds) six cs = true) :
    RadicalChecks J :=
  (six_iff J).mp (many_valid (derive_valid hG hd) hc)

end Turns.Reversal.Poles.Rad.Packed
