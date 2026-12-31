import Turns.ReversalProjectionProjectHigh
import Turns.ReversalProjectionProjectMul
import Turns.ReversalPolesHigh

/-! # High Laurent coefficients in a finite determinant window

Polynomial correction terms from the original regularization have
degree strictly less than the clearing power, so they do not affect
any requested high coefficient.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Transform
open Finset PowerSeries
open scoped LaurentPolynomial

section Ring
variable {K R : Type*} [CommRing K] [CommRing R] (φ : K →+* R) (x : Rˣ)

theorem lift_yp (k : ℕ) : lift φ x k (Y K ^ k) = C (x.val ^ k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,lift_one,pow_zero,map_one]
  | succ k ih =>
    have hy : Cut (↑(1:ℕ)) (Y K) := by simpa using (Cut.ycut (K:=K))
    rw [pow_succ,pow_succ,lift_mul φ x (Cut.yp k) hy,ih,lift_y,map_mul]

theorem lift_shift {n : ℕ} (r : ℕ) {f : K[T;T⁻¹]} (hf : Cut n f) :
    lift φ x (n+r) f = lift φ x n f * X^r := by
  have h : Cut (↑r) (1 : K[T;T⁻¹]) := Cut.one.mono (Int.natCast_nonneg _)
  simpa only [mul_one,lift_one] using lift_mul φ x hf h

theorem lift_scale {n : ℕ} (a : K) {f : K[T;T⁻¹]} (hf : Cut n f) :
    lift φ x n (LaurentPolynomial.C a * f) = C (φ a) * lift φ x n f := by
  have ha : Cut (↑(0:ℕ)) (LaurentPolynomial.C a) := by simpa using (Cut.const a)
  simpa only [zero_add,lift_const,pow_zero,mul_one] using lift_mul φ x ha hf


theorem lift_projTerm {k : ℕ} (m : ℕ) (d : Exp) {f : Ring K}
    {u : Index} (r : Extra) (h : Good f) (hk : needed d f ≤ k)
    (hu : u ∈ f.coeff.support) :
    lift φ x (main d+k) (projTerm k m d f u r) =
      if index u r = d then
        C (φ ((∏ j, phaseWeight m u r j : ℤ) : K)) * lift φ x (wd u) (f.coeff u) *
        C (x.val^(k+waveCount m r-(u 6+activeCount m r))) * X^(2*activeCount m r)
      else 0 := by
  rw [projTerm]
  split
  · rename_i hrd
    subst d
    let w := k + waveCount m r - (u 6 + activeCount m r)
    have h₀ := le_sup (f:=fun u : Index => u 6) hu
    have h₁ := count m r
    rw [needed] at hk
    change u 5 + (∑ j, r j) + _ ≤ k at hk
    have hk' : u 5 + (∑ j, r j) + u 6 ≤ k := (Nat.add_le_add_left h₀ _).trans hk
    have he : main (index u r)+k = wd u + w + 2*activeCount m r := by
      change u 0 + u 1 + u 2 + (u 5 + ∑ j, r j) + k = _
      unfold wd w
      omega
    have hh : Cut (↑(wd u + w : ℕ)) (f.coeff u * Y K ^ w) := by
      rw [Nat.cast_add]
      exact (h u).mul (Cut.yp w)
    rw [he,lift_shift φ x _ (hh.scale _),lift_scale φ x _ hh,
      lift_mul φ x (h u) (Cut.yp w), lift_yp,← mul_assoc]
  · exact map_zero _

theorem unit_cancel (x : Rˣ) {k a b : ℕ} (h : b ≤ k+a) :
    (x⁻¹).val^k * x.val^(k+a-b) = x.val^a * (x⁻¹).val^b := by
  have he : x.val^(k+a-b) = x.val^(k+a) * (x⁻¹).val^b := by
    conv_rhs => rw [←Nat.sub_add_cancel h,pow_add,mul_assoc,←mul_pow,←Units.val_mul,mul_inv_cancel,Units.val_one,one_pow,mul_one]
  rw [he,pow_add,←mul_assoc,←mul_assoc,←mul_pow,←Units.val_mul,inv_mul_cancel,Units.val_one,one_pow,one_mul]

/-- A single transformed term. The clearing degree is absent. -/
def rowTerm (m : ℕ) (d : Exp) (f : Ring K) (u : Index) (r : Extra) : R⟦X⟧ :=
  if index u r = d then
    C ((∏ j, phaseWeight m u r j : ℤ) : R) * lift φ x (wd u) (f.coeff u) *
      C (x.val^waveCount m r * (x⁻¹).val^(u 6+activeCount m r)) * X^(2*activeCount m r)
  else 0

theorem lift_normalized {k : ℕ} (m : ℕ) (d : Exp) {f : Ring K}
    {u : Index} (r : Extra) (h : Good f) (hk : needed d f ≤ k)
    (hu : u ∈ f.coeff.support) :
    C ((x⁻¹).val^k) * lift φ x (main d+k) (projTerm k m d f u r) =
      rowTerm φ x m d f u r := by
  rw [lift_projTerm φ x m d r h hk hu,rowTerm]
  split
  · rename_i hrd
    subst d
    have h₀ := le_sup (f:=fun u : Index => u 6) hu
    have h₁ := count m r
    rw [needed] at hk
    change u 5 + (∑ j, r j) + _ ≤ k at hk
    have hk' : u 5 + (∑ j, r j) + u 6 ≤ k := (Nat.add_le_add_left h₀ _).trans hk
    rw [←unit_cancel x (k:=k) (a:=waveCount m r) (b:=u 6+activeCount m r) (by omega),
      map_mul C,map_intCast φ]
    ring
  · exact mul_zero _

def row (m : ℕ) (d : Exp) (f : Ring K) :=
  ∑ u ∈ f.coeff.support, ∑ r ∈ window d, rowTerm φ x m d f u r

theorem lift_projected {k : ℕ} (m : ℕ) (d : Exp) {f : Ring K}
    (h : Good f) (hk : needed d f ≤ k) :
    C ((x⁻¹).val^k) * lift φ x (main d+k) (projected k m d f) = row φ x m d f := by
  simp only [projected,row,map_sum,mul_sum]
  exact sum_congr rfl fun _ hu => sum_congr rfl fun r _ =>
    lift_normalized φ x m d r h hk hu

end Ring

variable {K R : Type*} [NormedField K] [CharZero K] [CommRing R] (φ : K →+* R) (x : Rˣ)
    {d : Exp} {N j : ℕ} {f : K[T;T⁻¹]}

theorem lift_represents (h : Represents d N f) (hj : j ≤ main d) :
    φ (coeff j (Decay.expand (regular f))) * x.val^(j+depth K d N) =
      coeff (main d - j) (lift φ x (main d+depth K d N) (divided K d N)) := by
  have hd : Cut (↑(main d+depth K d N : ℕ)) (divided K d N) := by
    rw [Nat.cast_add]; exact Cut.divided d N
  have hj' := Nat.add_le_add_right hj (depth K d N)
  have hs : main d + depth K d N - (j + depth K d N) = main d - j := by omega
  rw [← hs, lift_high φ x _ hd hj', h.shift]

theorem lift_divided (d : Exp) (N : ℕ) (hj : j ≤ main d) :
    coeff (main d - j) (lift φ x (main d+depth K d N) (divided K d N)) =
      φ ((j:K)/6) * coeff (main d - j)
        (lift φ x (main d+depth K d N) (numerator K d N)) := by
  have hd : Cut (↑(main d+depth K d N : ℕ)) (divided K d N) := by
    rw [Nat.cast_add]; exact Cut.divided d N
  have hn : Cut (↑(main d+depth K d N : ℕ)) (numerator K d N) := by
    rw [Nat.cast_add]; exact Cut.numerator d N
  have hj' := Nat.add_le_add_right hj (depth K d N)
  have hs : main d + depth K d N - (j + depth K d N) = main d - j := by omega
  have he : coeff (j + depth K d N) (Decay.expand (regular (divided K d N))) =
      (j:K)/6 * coeff (j + depth K d N) (Decay.expand (regular (numerator K d N))) := by
    have hr (a b : K[T;T⁻¹]) : regular (a-b) = regular a - regular b := by
      simp only [regular,map_sub]
    simp only [divided,reg_scale,hr,regular_euler,map_mul,map_sub,
      expand_const,coeff_C_mul,coeff_euler,Nat.cast_add]
    rw [show algebraMap ℚ K (1/6) = 1/6 by norm_num]
    ring
  rw [← hs, lift_high φ x _ hd hj', lift_high φ x _ hn hj', he,map_mul,mul_assoc]

theorem lift_high_numerator (h : Represents d N f) (hj : j ≤ main d) :
    φ (coeff j (Decay.expand (regular f))) * x.val^(j+depth K d N) =
      φ ((j:K)/6) * coeff (main d - j)
        (lift φ x (main d+depth K d N) (numerator K d N)) :=
  (lift_represents φ x h hj).trans (lift_divided φ x d N hj)

/-- Four-sector sum after removing the arbitrary clearing power. -/
def rowSum (d : Exp) (N : ℕ) : R⟦X⟧ :=
  ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ) : R⟦X⟧) *
    row φ x m d (logarithm K m N)

theorem lift_sum (d : Exp) (N : ℕ) :
    C ((x⁻¹).val ^ depth K d N) *
      lift φ x (main d+depth K d N) (numerator K d N) = rowSum φ x d N := by
  rw [numerator,rowSum,map_sum,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hk : needed d (logarithm K m N) ≤ depth K d N :=
    le_sup (f:=fun m => needed d (logarithm K m N)) hm
  have ht : Cut (↑(main d+depth K d N : ℕ)) (projected (depth K d N) m d (logarithm K m N)) := by
    rw [Nat.cast_add]
    exact Cut.projected m d (Good.logarithm m N) hk
  rw [lift_scale φ x _ ht,mul_left_comm,lift_projected φ x m d (Good.logarithm m N) hk,
    map_natCast,map_natCast]

theorem lift_high_row (h : Represents d N f) (hj : j ≤ main d) :
    φ (coeff j (Decay.expand (regular f))) * x.val^j =
      φ ((j:K)/6) * coeff (main d - j) (rowSum φ x d N) := by
  rw [←lift_sum, coeff_C_mul,mul_left_comm,←lift_high_numerator φ x h hj,pow_add,
    ←mul_assoc _ (x.val^j),mul_left_comm,←mul_pow,←Units.val_mul,inv_mul_cancel,Units.val_one,
    one_pow,mul_one]

end Turns.Reversal.Straight.Infinity.Jet.Transform
