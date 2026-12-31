import Turns.ReversalMomentExactCheck
import Turns.PressureResidues

/-!
# The residual moment equations are inconsistent in characteristic zero

The coefficient table in the equations is the normalized cubic pressure.
The proof first establishes the polynomial obstruction for arbitrary values
of A, B, U, V, then specializes to A = x², B = x on the last pole.
-/

noncomputable section
namespace Turns.ReversalMoment.Exact

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

def point (A B U V Y : K) : Axis.Var → K
  | .a => A
  | .x => B
  | .y => U
  | .z => V
  | .d => Y
  | .H => 0

def form (A B U V : K) (n : ℕ) : K := aeval (point A B U V 0) (Sparse.ev (L n))

def row (x U V : K) : ℕ → K := form (x^2) x U V

private theorem unused (n : ℕ) (hn : n ∈ orders) : ∀ t ∈ L n, t.1 .d = 0 := by
  have h : orders.all (fun k => (L k).all (fun t => t.1 .d == 0)) := by decide +kernel
  intro t ht
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h n hn) t ht)

theorem form_eq (A B U V Y : K) (n : ℕ) (hn : n ∈ orders) :
    aeval (point A B U V Y) (Sparse.ev (L n)) = form A B U V n := by
  unfold form
  have h := unused n hn
  generalize L n = P at h ⊢
  induction P with
  | nil => simp [Sparse.ev]
  | cons t r ih =>
    have ht := h t (by simp)
    have hr := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [Sparse.ev, map_add, map_add, hr]
    simp [Sparse.evTerm, point, ht]

theorem fourth (A B U V : K) :
    form A B U V 4 = 4 * (B - A) * U + 2 * U^2 + 8 * V^2 := by
  simp [form, L, L4, Sparse.ev, Sparse.evTerm, point, powers]
  ring

theorem sixth (A B U V : K) :
    form A B U V 6 = 6 * (B^2 - A^2) * U + 12 * A * U^2 +
      24 * (B + U) * V^2 - 16 * V^3 := by
  simp [form, L, L6, Sparse.ev, Sparse.evTerm, point, powers]
  ring

theorem fourth_zero {A B U V Y : K} (he : ∀ n ∈ higher,
    form A B U V n = (Pressure.z n : K) * Y ^ (n/2-2) * form A B U V 4) :
    form A B U V 4 = 0 := by
  let φ := (aeval (point A B U V Y) : Axis.Poly →ₐ[ℚ] K)
  have hker : Ideal.span {f | ∃ n ∈ higher, f = Sparse.ev (G n)} ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro f ⟨n, hn, rfl⟩
    apply RingHom.mem_ker.mpr
    change aeval (point A B U V Y) (Sparse.ev (G n)) = 0
    have hno : n ∈ orders := List.mem_cons_of_mem _ hn
    have hn' : n ≤ 20 := by
      simp only [higher, List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    rw [generator, map_sub, map_mul, map_mul, map_intCast, map_pow, aeval_X,
      form_eq _ _ _ _ _ n hno, show L4 = L 4 from rfl, form_eq _ _ _ _ _ 4 (by decide),
      ← Pressure.z_table_le_twenty _ hn', he n hn, point, sub_self]
  have h := RingHom.mem_ker.mp (hker certificate)
  change aeval (point A B U V Y) (Sparse.ev L4 ^ 6) = 0 at h
  rw [map_pow, show L4 = L 4 from rfl, form_eq _ _ _ _ _ 4 (by decide)] at h
  exact eq_zero_of_pow_eq_zero h

theorem no_form {A B U V Q s : K} (hQ : Q ≠ 0) (hs : s ≠ 0)
    (he : ∀ n ∈ orders, form A B U V n = Q * (Pressure.z n : K) * s ^ n) : False := by
  have h4 : form A B U V 4 = Q * s ^ 4 := by
    rw [he 4 (by decide), Pressure.z_table_le_twenty 4 (by decide), Residue.pressure,
      Int.cast_one, mul_one]
  have hz : form A B U V 4 = 0 := by
    refine fourth_zero (Y := s^2) ?_
    intro n hn
    rw [he n (List.mem_cons_of_mem _ hn), h4, ← pow_mul]
    have hsum : 2*(n/2-2) + 4 = n := by
      simp only [higher, List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    conv_lhs => rhs; rw [← hsum, pow_add]
    ring
  exact (mul_ne_zero hQ (pow_ne_zero _ hs)) (h4.symm.trans hz)

theorem no_match {x U V Q s : K} (hQ : Q ≠ 0) (hs : s ≠ 0)
    (he : ∀ n ∈ orders, row x U V n = Q * (Pressure.z n : K) * s ^ n) : False :=
  no_form (A := x^2) (B := x) (U := U) (V := V) hQ hs he

end Turns.ReversalMoment.Exact
