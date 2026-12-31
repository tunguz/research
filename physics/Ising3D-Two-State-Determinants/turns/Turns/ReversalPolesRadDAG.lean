import Turns.ReversalPolesRadDecode

/-!
# Certificates for the eleven radical inclusions

Entries of a derivation are numbered backwards, starting at zero for the most
recent row. Each entry exhibits one polynomial as a linear combination of
earlier ones. Indices out of range denote the zero polynomial. No Gröbner
basis algorithm or leading-term condition enters the soundness argument.

For each target we check three successive Frobenius reductions. Reducing
after each cube lets the certificate avoid expanding a degree-81 reduction.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad

abbrev Base := List Chain
abbrev Cofactors := List (ℕ × Chain)
abbrev Rules := List (Chain × Cofactors)

def Valid (J : Ideal Poly) (G : Base) : Prop := ∀ t ∈ G, ev t ∈ J

def atRow (G : Base) (j : ℕ) := G[j]?.getD []

theorem atRow_mem {J : Ideal Poly} {G : Base} (hG : Valid J G) (j : ℕ) :
    ev (atRow G j) ∈ J := by
  unfold atRow
  cases hj : G[j]? with
  | none => exact J.zero_mem
  | some p => exact hG p (List.mem_of_getElem? hj)

def comb (G : Base) (c : Cofactors) : Chain := c.flatMap fun t => mul (atRow G t.1) t.2

theorem comb_mem {J : Ideal Poly} {G : Base} (hG : Valid J G) (c : Cofactors) :
    ev (comb G c) ∈ J := by
  induction c with
  | nil => exact J.zero_mem
  | cons t c ih =>
    change ev (mul (atRow G t.1) t.2 ++ comb G c) ∈ J
    rw [ev_append, ev_mul]
    exact J.add_mem (Ideal.mul_mem_right _ J (atRow_mem hG _)) ih

def derive (G : Base) : Rules → Base
  | [] => G
  | (v,_)::ds => derive (v::G) ds

def verify (G : Base) : Rules → Bool
  | [] => true
  | (v,c)::ds => agree v (comb G c) && verify (v::G) ds

theorem derive_valid {J : Ideal Poly} {G : Base} (hG : Valid J G) {ds : Rules}
    (h : verify G ds = true) : Valid J (derive G ds) := by
  induction ds generalizing G with
  | nil => exact hG
  | cons t ds ih =>
    obtain ⟨v,c⟩ := t
    simp only [verify, Bool.and_eq_true] at h
    refine ih ?_ h.2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [ev_agree h.1]
      exact comb_mem hG _
    · exact hG _ ht

structure Reduction where
  u : Chain
  v : Chain
  first : Cofactors
  second : Cofactors
  third : Cofactors

def verifyCube (G : Base) (q : Chain) (c : Reduction) : Bool :=
  agree (cube q) (c.u ++ comb G c.first) &&
  agree (cube c.u) (c.v ++ comb G c.second) &&
  agree (cube c.v) (comb G c.third)

private theorem cube_step {J : Ideal Poly} {G : Base} {u v : Chain} {c : Cofactors}
    (hG : Valid J G) (h : agree (cube u) (v ++ comb G c) = true) :
    Ideal.Quotient.mk J (ev u) ^ 3 = Ideal.Quotient.mk J (ev v) := by
  rw [← map_pow, ← ev_cube, ev_agree h, ev_append, map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr (comb_mem hG c), add_zero]

theorem verifyCube_sound {J : Ideal Poly} {G : Base} (hG : Valid J G)
    {q : Chain} {c : Reduction} (h : verifyCube G q c = true) :
    ev q ^ 27 ∈ J := by
  simp only [verifyCube, Bool.and_eq_true] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, show (27 : ℕ) = 3*3*3 from rfl,
    pow_mul, pow_mul, cube_step hG h.1.1, cube_step hG h.1.2, ← map_pow, ← ev_cube,
    ev_agree h.2, Ideal.Quotient.eq_zero_iff_mem]
  exact comb_mem hG _

end Turns.Reversal.Poles.Rad
