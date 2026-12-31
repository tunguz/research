import Turns.ReversalDecayEuler
import Turns.ReversalDecayFactors

/-!
# Residue comparison of the leading Euler derivatives

A regular derivative of a simple or double pole forces the numerator
to vanish at the pole, even after reduction at three. We use the cleared
rational equations directly, avoiding evaluation of Taylor series outside
their disks of convergence.
-/
noncomputable section
namespace Turns.Projection
open scoped PowerSeries Polynomial
open Polynomial Turns.Decay Turns.Decay.PoleGroup

variable {k : Type*} [Field k] {c : k} {f : k⟦X⟧} {A p : k[X]}

def RegularAt (u : k) (f : k⟦X⟧) : Prop := ∃ B : k[X], B.eval u ≠ 0 ∧ Regular B f

theorem RegularAt.cleared (h : RegularAt c f) (ha : A.eval c = 0)
    (he : f * ↑A = (↑p : k⟦X⟧)) : p.eval c = 0 := by
  obtain ⟨B,hB,q,hq⟩ := h
  have e : p*B = q*A := by rw [← coe_inj,coe_mul,coe_mul,← he,← hq,mul_right_comm]
  have h₀ := congrArg (eval c) e
  rw [eval_mul,eval_mul,ha,mul_zero] at h₀
  exact (mul_eq_zero.mp h₀).resolve_right hB

theorem RegularAt.euler (h : RegularAt c (PowerSeries.X * d⁄dX f))
    (hc : c ≠ 0) (ha : A.eval c = 0) (ha' : (derivative A).eval c ≠ 0)
    (m : ℕ) (hm : (m:k) + 1 ≠ 0)
    (he : f * ↑(A^(m+1)) = (↑p : k⟦X⟧)) : p.eval c = 0 := by
  have hd := congrArg (fun x => PowerSeries.derivative x) he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
    PowerSeries.derivative_coe,derivative_pow_succ,coe_mul,coe_mul] at hd
  have hf : PowerSeries.X * d⁄dX f * (↑(A^(m+1)*A : k[X]) : k⟦X⟧) =
      (↑(X*derivative p*A - X*C ((m:k)+1)*p*derivative A : k[X]) : k⟦X⟧) := by
    simp only [coe_mul,coe_sub,coe_X]
    rw [← hd, ← he, pow_succ, coe_mul]
    ring
  have h₀ := h.cleared (by rw [eval_mul,ha,mul_zero]) hf
  simp only [eval_mul,eval_sub,eval_X,eval_C,ha,mul_zero,zero_sub,neg_eq_zero,
    mul_eq_zero,hc,hm,ha',false_or,or_false] at h₀
  exact h₀

theorem regularAt_of_projection {R : Type*} [CommRing R] [Nontrivial R]
    (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a) (hc : c ≠ 0)
    {z : R⟦X⟧} (hz : z ∈ (ofResidue ρ hρ hc).split.ambient)
    (h : PowerSeries.map ρ ((ofResidue ρ hρ hc).split.part z) = 0) :
    RegularAt c⁻¹ (PowerSeries.map ρ z) := by
  obtain ⟨B,hB,hz'⟩ := (ofResidue ρ hρ hc).right_iff.mp
    ((ofResidue ρ hρ hc).split.part_mem hz).2
  have hr := hz'.map ρ
  rw [map_sub,h,sub_zero] at hr
  refine ⟨B.map ρ,?_,hr⟩
  clear hr hz'
  change B ∈ Submonoid.closure (insert X (factor '' {b | ρ b ≠ c})) at hB
  induction hB using Submonoid.closure_induction with
  | one => simp
  | mul A B _ _ hA hB => rw [Polynomial.map_mul,eval_mul]; exact mul_ne_zero hA hB
  | mem p hp =>
    rcases hp with rfl | ⟨a,ha,rfl⟩
    · simpa using inv_ne_zero hc
    simp only [factor,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,eval_sub,eval_mul,eval_one,eval_X,eval_C]
    intro he
    exact ha (by field_simp at he; linear_combination -he)

def numerator (M B P E Q : k) : k[X] :=
  C (B*P)*X - factor M*C Q - C E*X*factor (M-B)

/-- The two fractions are the reduced parts of degrees one and two. -/
structure Initial (M B P E Q : k) : Prop where
  linear : ∃ f : k⟦X⟧, f * ↑(factor M) =
      (↑(-(X*C P - C (2*E)*X^2) : k[X]) : k⟦X⟧) ∧
    (M ≠ 0 → RegularAt M⁻¹ (PowerSeries.X * d⁄dX f))
  square : ∃ g : k⟦X⟧, g * ↑((factor (M-B)*factor (M+B))^2 : k[X]) =
      (↑(-X^2 * numerator M B P E Q ^2 : k[X]) : k⟦X⟧) ∧
    (M+B ≠ 0 → RegularAt (M+B)⁻¹ (PowerSeries.X * d⁄dX g)) ∧
    (M-B ≠ 0 → RegularAt (M-B)⁻¹ (PowerSeries.X * d⁄dX g))

variable {M B P E Q : k}

theorem Initial.first (h : Initial M B P E Q) (hM : M ≠ 0) : M*P = 2*E := by
  obtain ⟨f,hf,hr⟩ := h.linear
  have he := (hr hM).euler (A := factor M) (p := -(X*C P - C (2*E)*X^2))
    (inv_ne_zero hM) (by simp [factor,hM]) (by simp [factor,hM])
    0 (by simp) (by simpa using hf)
  simp only [eval_neg,eval_sub,eval_mul,eval_C,eval_X,eval_pow,neg_eq_zero] at he
  field_simp at he
  linear_combination he


variable [CharP k 3]

theorem two_ne : (2:k) ≠ 0 := by
  simpa using (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)

omit [CharP k 3] in
theorem factor_nonzero {a b : k} (ha : a ≠ 0) (hb : b ≠ a) :
    (factor b).eval a⁻¹ ≠ 0 := by
  simp only [factor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  intro h
  field_simp at h
  rw [mul_zero] at h
  exact hb (sub_eq_zero.mp h).symm

omit [CharP k 3] in
theorem factor_deriv {a b : k} (ha : a ≠ 0) (hb : b ≠ a) :
    (derivative (factor b*factor a)).eval a⁻¹ ≠ 0 := by
  rw [derivative_mul,eval_add,eval_mul,eval_mul]
  have e : (factor a).eval a⁻¹ = 0 := by simp [factor,ha]
  rw [e,mul_zero,zero_add]
  exact mul_ne_zero (factor_nonzero ha hb) (by simp [factor,ha])

theorem slopes (hb : B ≠ 0) : M-B ≠ M+B := by
  intro he
  have : (2:k)*B = 0 := by linear_combination -he
  exact (mul_ne_zero two_ne hb) this

private theorem regular_square {x : k}
    (hx : x ≠ 0) (ha : A.eval x⁻¹ = 0) (ha' : (derivative A).eval x⁻¹ ≠ 0)
    (h : RegularAt x⁻¹ (PowerSeries.X * d⁄dX f))
    (hf : f * ↑(A^2) = (↑(-X^2 * p ^2 : k[X]) : k⟦X⟧)) :
    p.eval x⁻¹ = 0 := by
  have he := h.euler (inv_ne_zero hx) ha ha' 1
    (by simpa only [Nat.cast_one,one_add_one_eq_two] using (two_ne (k:=k))) hf
  simp [hx] at he
  exact he

theorem Initial.second (h : Initial M B P E Q) (hb : B ≠ 0) (hp : M+B ≠ 0) :
    (M+B)*(P-Q) = 2*E := by
  obtain ⟨g,hg,hr,_⟩ := h.square
  have he := regular_square hp (by rw [eval_mul]; simp [factor,hp])
    (factor_deriv hp (slopes hb)) (hr hp) hg
  simp only [numerator, factor,eval_sub,eval_mul,eval_C,eval_X,eval_one] at he
  field_simp at he
  apply mul_left_cancel₀ hb
  linear_combination he

theorem Initial.common (h : Initial M B P E Q) (hb : B ≠ 0) (hc : M-B ≠ 0) :
    P+Q = 0 := by
  obtain ⟨g,hg,_,hr⟩ := h.square
  have hd := factor_deriv hc (slopes hb).symm
  rw [mul_comm (factor _)] at hd
  have he := regular_square hc (by rw [eval_mul]; simp [factor,hc]) hd (hr hc) hg
  simp only [numerator, factor,eval_sub,eval_mul,eval_C,eval_X,eval_one] at he
  field_simp at he
  apply mul_left_cancel₀ hb
  linear_combination he

end Turns.Projection
