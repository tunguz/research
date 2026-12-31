import Magnetization.Separation

/-!
# Positivity and size of the Bernstein perturbation

In the odds coordinate `u = p/(1-p)`, the operator
`P ↦ (1+u)P' - NP` encodes successive differences of degree-`N`
Bernstein entries. The two factors `Q = 1+u` and `T = u(2+u)`
obey `Q² = 1+T`. This gives the coefficient comparisons directly.
-/

open Polynomial Finset
noncomputable section
namespace Magnetization.Separation

def Q : ℝ[X] := 1 + X
def T : ℝ[X] := X*(2+X)
def shape (r s : ℕ) := T^r * Q^s

def numerator (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  T^n * ∑ k ∈ range (2*n+1), C (a k) * Q^(4*n-2*k)

theorem wang_eq (n j : ℕ) (a : ℕ → ℝ) :
    Pairs.wang n j a = (numerator n a).coeff j / (central n * ((6*n).choose j : ℝ)) := rfl

def Pos (P : ℝ[X]) := ∀ i, 0 ≤ P.coeff i

theorem Pos.add {P R : ℝ[X]} (hp : Pos P) (hr : Pos R) : Pos (P+R) :=
  fun i ↦ by rw [coeff_add]; exact add_nonneg (hp i) (hr i)

theorem Pos.mul {P R : ℝ[X]} (hp : Pos P) (hr : Pos R) : Pos (P*R) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg (fun k _ ↦ mul_nonneg (hp k.1) (hr k.2))

theorem pos_C {a : ℝ} (ha : 0 ≤ a) : Pos (C a) := by
  intro i
  rw [coeff_C]
  split <;> simp [ha]

theorem pos_one : Pos 1 := by simpa using pos_C zero_le_one

theorem pos_X : Pos X := by
  intro i
  rw [coeff_X]
  split <;> simp

theorem Pos.pow {P : ℝ[X]} (hp : Pos P) (r : ℕ) : Pos (P^r) := by
  induction r with
  | zero => simpa using pos_one
  | succ r ih => rw [pow_succ]; exact ih.mul hp

theorem pos_Q : Pos Q := pos_one.add pos_X

theorem pos_T : Pos T :=
  pos_X.mul ((show Pos (2:ℝ[X]) by simpa only [map_ofNat] using pos_C (by norm_num : (0:ℝ) ≤ 2)).add pos_X)

theorem pos_shape (r s : ℕ) : Pos (shape r s) := (pos_T.pow _).mul (pos_Q.pow _)

theorem Q_sq : Q^2 = 1+T := by unfold Q T; ring

theorem shape_drop (r s t : ℕ) : Pos (shape r (s+2*t) - shape (r+t) s) := by
  have h : Pos (Q^(2*t) - T^t) := by
    induction t with
    | zero => intro k; simp
    | succ t ih =>
      rw [Nat.mul_succ, pow_add, Q_sq, pow_succ T,
        show Q^(2*t)*(1+T)-T^t*T = Q^(2*t)+(Q^(2*t)-T^t)*T by ring]
      exact (pos_Q.pow _).add (ih.mul pos_T)
  unfold shape
  rw [pow_add, pow_add, show T^r*(Q^s*Q^(2*t))-T^r*T^t*Q^s =
    shape r s * (Q^(2*t) - T^t) by unfold shape; ring]
  exact (pos_shape _ _).mul h

def trend (N : ℕ) (P : ℝ[X]) : ℝ[X] := Q * derivative P - N * P

theorem trend_C_mul (N : ℕ) (a : ℝ) (P : ℝ[X]) :
    trend N (C a * P) = C a * trend N P := by
  simp only [trend, derivative_C_mul]
  ring

theorem trend_add (N : ℕ) (P R : ℝ[X]) :
    trend N (P+R) = trend N P + trend N R := by
  simp only [trend, map_add]
  ring

theorem trend_shape (N r s : ℕ) (hr : 0 < r) :
    trend N (shape r s) =
      C (2*(r:ℝ)) * shape (r-1) s +
      C (2*(r:ℝ)+s-N) * shape r s := by
  have hq : Q * derivative (Q^s) = C (s:ℝ) * Q^s := by
    cases s with
    | zero => simp
    | succ s =>
      rw [derivative_pow_succ, pow_succ]
      have hd : derivative Q = 1 := by simp [Q]
      rw [hd, Nat.cast_succ]
      ring
  have ht : Q * derivative (T^r) = C (2*(r:ℝ)) * (T^(r-1)+T^r) := by
    have hd : derivative T = 2*Q := by simp [T, Q, derivative_mul]; ring
    rw [derivative_pow, hd, map_mul, map_ofNat]
    calc
      _ = 2 * C (r:ℝ) * T^(r-1) * Q^2 := by ring
      _ = _ := by rw [Q_sq, mul_add, mul_one, mul_assoc _ (T^(r-1)), ← pow_succ,
          Nat.sub_add_cancel hr]; ring
  unfold trend shape
  rw [derivative_mul, mul_add, ← mul_assoc Q (derivative _), ht, mul_left_comm Q _ (derivative _),
    hq, map_sub, map_add, map_natCast, map_natCast]
  ring

theorem coeff_trend (N j : ℕ) (P : ℝ[X]) :
    (trend N P).coeff j =
      (j+1:ℝ)*P.coeff (j+1) - ((N:ℝ)-j) * P.coeff j := by
  rw [trend, Q, add_mul, one_mul, coeff_sub, coeff_add, coeff_natCast_mul, coeff_derivative]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

theorem increasing {n : ℕ} {a : ℕ → ℝ}
    (h : Pos (trend (6*n) (numerator n a))) (j : ℕ) (hj : j < 6*n) :
    Pairs.wang n j a ≤ Pairs.wang n (j+1) a := by
  have hc := central_pos n
  have h1 : (0:ℝ) < (↑((6*n).choose j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj.le)
  have h2 : (0:ℝ) < (↑((6*n).choose (j+1)) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hx := h j
  rw [coeff_trend, sub_nonneg] at hx
  have hb := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (6*n) j)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at hb
  rw [wang_eq, wang_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
  linear_combination
    central n * ((6*n).choose j : ℝ) * hx + central n * (numerator n a).coeff j * hb

def flux (n k : ℕ) : ℝ[X] :=
  C (2*((n:ℝ)+k)*multiplicity n k) * shape (n-1) (4*n-2*k)

def prev (n k : ℕ) : ℝ[X] := if k = 0 then 0 else flux n (k-1)

theorem flux_term {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ 2*n) :
    trend (6*n) (C (base n k) * shape n (4*n-2*k)) =
      C (v n k) * (flux n k - prev n k) := by
  rw [trend_C_mul, trend_shape _ _ _ hn, Nat.cast_sub (by omega)]
  push_cast
  rw [show 2*(n:ℝ)+(4*n-2*k)-6*n = -(2*k) by ring]
  have he : prev n k = C (2*(k:ℝ)*multiplicity n k) *
      (shape (n-1) (4*n-2*k)+shape n (4*n-2*k)) := by
    cases k with
    | zero => simp [prev]
    | succ k =>
      rw [prev, ite_eq_right (by omega), Nat.succ_sub_one, flux, Nat.cast_succ,
        mul_assoc 2, mul_assoc 2, mult_step hn k, mul_comm (multiplicity n (k+1))]
      rw [show 4*n-2*k = 4*n-2*(k+1)+2 by omega]
      unfold shape
      rw [pow_add, Q_sq, mul_add, mul_one, mul_add, ← mul_assoc (T^(n-1)) _ T, mul_right_comm _ _ T,
        ← pow_succ, Nat.sub_add_cancel hn]
  rw [he, flux, base]
  simp only [map_mul, map_add, map_neg]
  ring

theorem trend_base {n : ℕ} (hn : 0 < n) :
    trend (6*n) (numerator n (base n)) =
      ∑ k ∈ range (2*n+1), C (v n k - v n (k+1)) * flux n k := by
  have hP : numerator n (base n) = ∑ k ∈ range (2*n+1),
      C (base n k) * shape n (4*n-2*k) := by
    rw [numerator, Finset.mul_sum]
    exact sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
  rw [hP]
  have hT : ∀ f : ℕ → ℝ[X], trend (6*n) (∑ k ∈ range (2*n+1), f k) =
      ∑ k ∈ range (2*n+1), trend (6*n) (f k) := by
    intro f
    simp only [trend, derivative_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hT, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  let R (k : ℕ) := C (v n k) * prev n k
  have hs : ∑ k ∈ range (2*n+1), (R (k+1) - R k) = 0 := by
    rw [sum_range_sub, show R (2*n+1) = 0 by simp [R, v_zero hn (by omega : 2*n < 2*n+1)]]
    simp [R, prev]
  refine Eq.trans (Finset.sum_congr rfl ?_) hs
  intro k hk
  rw [flux_term hn k (by simp at hk; omega), map_sub]
  have h : prev n (k+1) = flux n k := by simp [prev]
  unfold R
  rw [h]
  ring

theorem flux_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Pos (C (v n k - v n (k+1)) * flux n k) := by
  have hd := multiplicity_pos hn k
  exact (pos_C (sub_nonneg.mpr (v_anti hn (Nat.le_succ _)))).mul
    ((pos_C (by positivity)).mul (pos_shape _ _))

theorem trend_base_pos {n : ℕ} (hn : 0 < n) :
    Pos (trend (6*n) (numerator n (base n))) := by
  rw [trend_base hn]
  intro i
  rw [finsetSum_coeff]
  exact sum_nonneg (fun k _ ↦ flux_pos hn k i)

theorem numerator_add (n : ℕ) (a b : ℕ → ℝ) :
    numerator n (fun k ↦ a k + b k) = numerator n a + numerator n b := by
  simp only [numerator, map_add, add_mul, Finset.sum_add_distrib, mul_add]

/-- Expanding the perturbation in the odds coordinate removes the alternating
signs of all its ordinary coefficients. -/
theorem numerator_perturb (m : ℕ) :
    numerator (4*m) (perturb m) = C (amplitude m) * shape (2*(4*m)) (2*(4*m)-2*m) := by
  let n := 4*m
  have hx : ∑ k ∈ range (2*n+1), C (perturb m k) * Q^(4*n-2*k) =
      ∑ i ∈ range (n+1), C (perturb m (i+m)) * Q^(4*n-2*(i+m)) := by
    have he := sum_Ico_eq_sum_range (f := fun k ↦ C (perturb m k) * Q^(4*n-2*k))
      (m := m) (n := m+(n+1))
    rw [Nat.add_sub_cancel_left] at he
    simp_rw [Nat.add_comm _ m]
    rw [← he]
    have hsub : Ico m (m+(n+1)) ⊆ range (2*n+1) := by
      intro i hi
      simp at hi ⊢
      unfold n at *
      omega
    symm
    apply sum_subset hsub
    intro k hk h
    simp at h
    rcases lt_or_ge k m with hkm | hkm
    · simp [perturb, hkm.not_ge]
    · rw [perturb_zero (by unfold n at *; specialize h hkm; omega)]
      simp
  have hy : ∑ i ∈ range (n+1), C (perturb m (i+m)) * Q^(4*n-2*(i+m)) =
      C (amplitude m) * (T^n * Q^(2*n-2*m)) := by
    rw [show T = -1 + Q^2 by rw [Q_sq]; ring, add_pow, sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := by simpa using hi
    rw [perturb, ite_eq_left (by omega), Nat.add_sub_cancel,
      show 4*n-2*(i+m) = 2*(n-i)+(2*n-2*m) by unfold n at *; omega,
      pow_add, ← pow_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, n]
    ring
  change T^n * _ = C (amplitude m) * shape (2*n) (2*n-2*m)
  rw [hx, hy, shape, two_mul n, pow_add]
  ring

private theorem reserve {m : ℕ} (hm : 32 ≤ m) (j : ℕ) :
    2*(m:ℝ)*amplitude m * (shape (2*(4*m)) (2*(4*m)-2*m)).coeff j ≤
      (trend (6*(4*m)) (numerator (4*m) (base (4*m)))).coeff j := by
  have hp : 0 < 4*m := by omega
  rw [trend_base hp, finsetSum_coeff]
  refine le_trans ?_ (single_le_sum
    (f := fun k ↦ (C (v (4*m) k - v (4*m) (k+1)) * flux (4*m) k).coeff j)
    (fun k _ ↦ flux_pos hp k j)
    (show m-1 ∈ range (2*(4*m)+1) by simp; omega))
  have hshape := shape_drop (4*m-1) (2*(4*m)-2*m) (4*m+1) j
  rw [coeff_sub, sub_nonneg, show 4*m-1+(4*m+1) = 2*(4*m) by omega,
    show 2*(4*m)-2*m+2*(4*m+1) = 4*(4*m)-2*(m-1) by omega] at hshape
  have hx := mult_step hp (m-1)
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    at hx
  rw [flux, coeff_C_mul, coeff_C_mul, Nat.sub_add_cancel (show 1 ≤ m by omega),
    Nat.cast_sub (by omega), Nat.cast_one, mul_assoc 2 _ (multiplicity _ _), hx]
  have ha := amplitude_nonneg m
  calc
    _ ≤ 2*(m:ℝ) * (multiplicity (4*m) m * (v (4*m) (m-1) - v (4*m) m)) *
          (shape (4*m-1) (4*(4*m)-2*(m-1))).coeff j :=
      mul_le_mul (mul_le_mul_of_nonneg_left (absorption hm) (by positivity))
        hshape (pos_shape _ _ _) (by have := ha.trans (absorption hm); positivity)
    _ = _ := by ring

theorem trend_shifted_pos {m : ℕ} (hm : 32 ≤ m) :
    Pos (trend (6*(4*m)) (numerator (4*m) (fun k ↦ base (4*m) k + perturb m k))) := by
  rw [numerator_add, trend_add, numerator_perturb, trend_C_mul, trend_shape _ _ _ (by omega)]
  intro j
  rw [coeff_add, coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul,
    Nat.cast_sub (by omega : 2*m ≤ 2*(4*m))]
  push_cast
  have h := reserve hm j
  have ha := amplitude_nonneg m
  have hpos := mul_nonneg (mul_nonneg ha (Nat.cast_nonneg m : (0:ℝ) ≤ m))
    (pos_shape (2*(4*m)-1) (2*(4*m)-2*m) j)
  linarith only [h, hpos]

private theorem pair_mass {n m j : ℕ} (hn : 0 < n) (hm : m ≤ 2*n) (hj : j ≤ 6*n) :
    multiplicity n m * (shape n (4*n-2*m)).coeff j ≤ ((6*n).choose j : ℝ) := by
  have hd : (0:ℝ) < (↑((6*n).choose j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hp : Pairs.probability n j m ≤ 1 := by
    unfold Pairs.probability
    rw [div_le_one (by rw [Pairs.markings_card]; exact hd), Nat.cast_le]
    exact card_filter_le _ _
  rw [Pairs.probability_eq n j m hn hm, div_mul_eq_mul_div, div_le_one hd] at hp
  exact hp

/-- Every Bernstein perturbation is bounded by an exponentially small
multiple of the conditional mass for `L=m`, uniformly in the rank. -/
theorem wang_change {m j : ℕ} (hm : 0 < m) (hj : j ≤ 6*(4*m)) :
    |Pairs.wang (4*m) j (fun k ↦ base (4*m) k + perturb m k) -
      Pairs.wang (4*m) j (base (4*m))| ≤ (1/2:ℝ)^(m/4) / 10 := by
  have hshape := shape_drop (4*m) (2*(4*m)-2*m) (4*m) j
  rw [coeff_sub, sub_nonneg, show 4*m+4*m = 2*(4*m) by omega,
    show 2*(4*m)-2*m+2*(4*m) = 4*(4*m)-2*m by omega] at hshape
  have hmass := pair_mass (show 0 < 4*m by omega) (show m ≤ 2*(4*m) by omega) hj
  let c := (1/2:ℝ)^(m/4) / 10
  have hc := central_pos (4*m)
  have hd : (0:ℝ) < (↑((6*(4*m)).choose j) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have ha := amplitude_nonneg m
  have hv := mul_nonneg ha (pos_shape (2*(4*m)) (2*(4*m)-2*m) j)
  rw [wang_eq, wang_eq, numerator_add, coeff_add, add_div, add_sub_cancel_left,
    numerator_perturb, coeff_C_mul, abs_of_nonneg (div_nonneg hv (by positivity)),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ central (4*m)*multiplicity (4*m) m*c * (shape (4*m) (4*(4*m)-2*m)).coeff j :=
      mul_le_mul (amplitude_small hm) hshape (pos_shape _ _ _) (ha.trans (amplitude_small hm))
    _ = c * central (4*m) *
        (multiplicity (4*m) m * (shape (4*m) (4*(4*m)-2*m)).coeff j) := by ring
    _ ≤ c * central (4*m) * ((6*(4*m)).choose j : ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by unfold c; positivity)
    _ = _ := mul_assoc _ _ _

theorem endpoints {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (ha : a 0 = central n) :
    Pairs.wang n 0 a = 0 ∧ Pairs.wang n (6*n) a = 1 := by
  have h0 := Pairs.bernstein n a 0
  have h1 := Pairs.bernstein n a 1
  rw [sum_eq_single (s := range (6*n+1)) 0] at h0
  · rw [sum_eq_single (s := range (6*n+1)) (6*n)] at h1
    · constructor
      · simpa [zero_pow hn.ne'] using h0.symm
      · have he : (∑ k ∈ range (2*n+1), a k * ((1-(1:ℝ))^2)^k) = central n := by
          rw [sum_eq_single 0]
          · simpa using ha
          · intro k _ hk
            simp [zero_pow hk]
          · simp
        rw [he] at h1
        change (1 - (1 - (1:ℝ))^2)^n / central n * central n = _ at h1
        simpa [(central_pos n).ne'] using h1.symm
    · intro k hk hne
      have h : 6*n-k ≠ 0 := by simp at hk; omega
      simp [zero_pow h]
    · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

end Magnetization.Separation
