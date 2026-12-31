import Turns.PressureTwentyFour

/-!
# The norm obstruction at the second straight boundary

Work in the original bond variable, so that the limiting variable of
the straight calculation is `X^2`.  Clearing the rational exponent
allows both sign choices without defining rational powers in the
residue field.  The first two log coefficients at a given order are
encoded by additive combinations to avoid division in the residue field.
-/
noncomputable section
namespace Turns.Reversal.Straight
open PowerSeries

variable {K : Type*} [Field K] {F G : K⟦X⟧} {d : ℕ}

/-- Constant term one and no positive coefficients below degree d. -/
private def Gap (d : ℕ) (F : K⟦X⟧) : Prop :=
  coeff 0 F = 1 ∧ ∀ i : ℕ, 0 < i → i < d → coeff i F = 0

private theorem Gap.mul (f : Gap d F) (g : Gap d G) : Gap d (F * G) := by
  constructor
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
      f.1, g.1, mul_one]
  intro i hi hid
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => coeff j F * coeff k G)]
  apply Finset.sum_eq_zero
  intro j hj
  replace hj := Finset.mem_range.mp hj
  by_cases hz : j = 0
  · rw [hz, Nat.sub_zero, g.2 i hi hid, mul_zero]
  rw [f.2 j (by omega) (by omega), zero_mul]

private theorem gap_one (d : ℕ) : Gap d (1 : K⟦X⟧) := by
  exact ⟨by simp, fun i hi _ => by simp [hi.ne']⟩

private theorem Gap.pow (f : Gap d F) (n : ℕ) : Gap d (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gap_one d
  | succ n ih => rw [pow_succ]; exact ih.mul f

private theorem sumOnly (s : Finset ℕ) (k : ℕ) (f : ℕ → K) (hk : k ∈ s) :
    (∑ i ∈ s, if i = k then f i else 0) = f k := by
  rw [Finset.sum_ite_eq', ite_eq_left hk]

private theorem Gap.first (hd : 0 < d) (f : Gap d F) (g : Gap d G) :
    coeff d (F * G) = coeff d F + coeff d G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => coeff j F * coeff k G)]
  let s := Finset.range (d+1)
  have h0 : 0 ∈ s := Finset.mem_range.mpr (by omega)
  have hd' : d ∈ s := Finset.mem_range.mpr (by omega)
  rw [← sumOnly s d (fun _ => coeff d F) hd',
      ← sumOnly s 0 (fun _ => coeff d G) h0, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  replace hj := Finset.mem_range.mp hj
  by_cases hz : j = 0
  · simp [hz,f.1,hd.ne]
  by_cases he : j = d
  · simp [he,g.1,hd.ne']
  simp [hz,he,f.2 j (by omega) (by omega)]

private theorem Gap.second (hd : 0 < d) (f : Gap d F) (g : Gap d G) :
    coeff (2*d) (F * G) = coeff (2*d) F + coeff d F * coeff d G + coeff (2*d) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => coeff j F * coeff k G)]
  let s := Finset.range (2*d+1)
  have h0 : 0 ∈ s := Finset.mem_range.mpr (by omega)
  have hd' : d ∈ s := Finset.mem_range.mpr (by omega)
  have ht : 2*d ∈ s := Finset.mem_range.mpr (by omega)
  rw [← sumOnly s (2*d) (fun _ => coeff (2*d) F) ht,
      ← sumOnly s d (fun _ => coeff d F * coeff d G) hd',
      ← sumOnly s 0 (fun _ => coeff (2*d) G) h0,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  replace hj := Finset.mem_range.mp hj
  have ht0 : 2*d ≠ 0 := by omega
  have htd : 2*d ≠ d := by omega
  by_cases hz : j = 0
  · simp only [hz, Nat.sub_zero, f.1, one_mul, ite_eq_right ht0.symm, ite_eq_right hd.ne, ite_true,
      zero_add]
  by_cases ht' : j = 2*d
  · simp only [ht', Nat.sub_self, g.1, mul_one, ite_true, ite_eq_right htd, ite_eq_right ht0, add_zero]
  by_cases he : j = d
  · simp only [he, show 2*d - d = d by omega, ite_true, ite_eq_right hd.ne', ite_eq_right htd.symm,
      zero_add, add_zero]
  simp only [ite_eq_right hz, ite_eq_right he, ite_eq_right ht', add_zero]
  rcases lt_or_gt_of_ne he with hj'|hj'
  · rw [f.2 j (by omega) hj', zero_mul]
  · rw [g.2 _ (by omega) (by omega), mul_zero]

/-- Twice the leading logarithmic coefficient at degree 2d. -/
private def primitive (d : ℕ) (F : K⟦X⟧) : K := 2 * coeff (2*d) F - coeff d F ^ 2

private theorem Gap.primitive_mul (hd : 0 < d) (f : Gap d F) (g : Gap d G) :
    primitive d (F * G) = primitive d F + primitive d G := by
  simp only [primitive, f.first hd g, f.second hd g]
  ring

private theorem Gap.jet_pow (hd : 0 < d) (f : Gap d F) (n : ℕ) :
    coeff d (F ^ n) = (n : K) * coeff d F ∧
    primitive d (F ^ n) = (n : K) * primitive d F := by
  induction n with
  | zero => simp [primitive,hd.ne',show 2*d ≠ 0 by omega]
  | succ n ih =>
    rw [pow_succ, (f.pow n).primitive_mul hd f, (f.pow n).first hd f, ih.1, ih.2,
      Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact ⟨rfl,rfl⟩

/-- The reduced norm on the R=C=0 stratum. -/
def normModel (D : K) : K⟦X⟧ :=
  let T := C (D ^ 9) * X ^ 18
  1 - T - T ^ 2 + T ^ 3

private theorem coeff_normModel (D : K) (i : ℕ) :
    coeff i (normModel D) =
      (if i = 0 then 1 else 0) - D^9 * (if i = 18 then 1 else 0)
      - (D ^ 9)^2 * (if i = 36 then 1 else 0) +
      (D ^ 9)^3 * (if i = 54 then 1 else 0) := by
  unfold normModel
  simp only [map_add, map_sub, coeff_one, mul_pow, ← map_pow, ← pow_mul, coeff_C_mul,
    coeff_X_pow]

private theorem gap_norm (D : K) : Gap 18 (normModel D) := by
  constructor
  · simp [coeff_normModel]
  intro i hi hid
  simp [coeff_normModel, hi.ne', hid.ne, show i ≠ 36 by omega, show i ≠ 54 by omega]

variable [CharP K 3]

/-- The power series of the physical exponential reduced into K. -/
def reducedPressure (K : Type*) [Field K] : K⟦X⟧ :=
  PowerSeries.map (Int.castRingHom K) Euler.pressureUnit

/-- Either sign of a rational multiplier with denominator prime to 3. -/
def Target (N : K⟦X⟧) : Prop :=
  ∃ a b : ℕ, a ≠ 0 ∧ ¬ 3 ∣ b ∧
    (reducedPressure K ^ a = N ^ b ∨ reducedPressure K ^ a * N ^ b = 1)

private theorem coeff_lambda (i : ℕ) (hi : i ≤ 12) :
    coeff i (reducedPressure K) =
      if i = 0 ∨ i = 6 ∨ i = 12 then 1 else 0 := by
  have hm := Pressure.exp_mod_three_le_twenty_four i (by omega)
  rw [ite_eq_right (show i ≠ 24 by omega)] at hm
  unfold reducedPressure
  rw [coeff_map, Int.coe_castRingHom]
  have hv : (((coeff i Euler.pressureUnit) % 3 : ℤ) : K) = ((coeff i Euler.pressureUnit : ℤ) : K) := by
    have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
    rw [Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h3, zero_mul, sub_zero]
  change ((coeff i Euler.pressureUnit : ℤ) : K) = _
  rw [← hv, hm]
  split <;> simp

private theorem gap_lambda : Gap 6 (reducedPressure K) := by
  constructor
  · simp [coeff_lambda 0 (by decide)]
  intro i hi hid
  rw [coeff_lambda i (by omega), ite_eq_right (by omega)]

private theorem gap_cube : Gap 18 (reducedPressure K ^ 3) := by
  rw [← map_frobenius_expand 3 (by decide)]
  constructor
  · rw [coeff_map, coeff_expand, ite_eq_left (by decide), show 0/3 = 0 by decide,
      gap_lambda.1, map_one]
  intro i hi hid
  rw [coeff_map, coeff_expand]
  split
  · rw [gap_lambda.2 _ (by omega) (by omega), map_zero]
  · exact map_zero _

private theorem jet_cube :
    coeff 18 (reducedPressure K ^ 3) = 1 ∧ primitive 18 (reducedPressure K ^ 3) = 1 := by
  rw [← map_frobenius_expand 3 (by decide)]
  have c (i : ℕ) (hi : i = 18 ∨ i = 36) :
      coeff i (PowerSeries.map (frobenius K 3)
        (expand 3 (by decide) (reducedPressure K))) = 1 := by
    rw [coeff_map, coeff_expand, ite_eq_left (by omega), coeff_lambda _ (by omega),
      ite_eq_left (by omega), map_one]
  rw [primitive, c 18 (by decide), c _ (by decide)]
  exact ⟨rfl, by ring⟩

private theorem jet_norm (D : K) :
    coeff 18 (normModel D) = -D^9 ∧ primitive 18 (normModel D) = 0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  norm_num [primitive, coeff_normModel]
  linear_combination -D^18 * h3

private theorem obstruction {a b : ℕ} {D : K} (hb : ¬ 3 ∣ b)
    (h : reducedPressure K ^ a = normModel D ^ b ∨
      reducedPressure K ^ a * normModel D ^ b = 1) : D = 0 := by
  have g₆ : Gap 6 (normModel D) := ⟨(gap_norm D).1,fun i hi hd =>
    (gap_norm D).2 i hi (by omega)⟩
  have ha : 3 ∣ a := by
    have hF := (gap_lambda (K := K) |>.jet_pow (by decide) a).1
    have hG := (g₆.jet_pow (by decide) b).1
    rw [coeff_lambda _ (by decide), ite_eq_left (by decide), mul_one] at hF
    rw [(gap_norm D).2 _ (by decide) (by decide), mul_zero] at hG
    apply (CharP.cast_eq_zero_iff K 3 a).mp
    rcases h with he|he
    · rw [← hF, he, hG]
    · have hm := (gap_lambda.pow a).first (by decide) (g₆.pow b)
      rw [he, coeff_one, ite_eq_right (by decide), hF, hG, add_zero] at hm
      exact hm.symm
  obtain ⟨n,rfl⟩ := ha
  rw [pow_mul] at h
  obtain ⟨f₁,f₂⟩ := gap_cube (K := K) |>.jet_pow (by decide) n
  obtain ⟨g₁,g₂⟩ := (gap_norm D).jet_pow (by decide) b
  rw [jet_cube.1, mul_one] at f₁
  rw [jet_cube.2, mul_one] at f₂
  rw [(jet_norm D).1] at g₁
  rw [(jet_norm D).2, mul_zero] at g₂
  have hz : (b : K) * -D^9 = 0 := by
    rcases h with he|he
    · rw [← g₁, ← he, f₁, ← f₂, he, g₂]
    have h1 := (gap_cube.pow n).first (by decide) ((gap_norm D).pow b)
    have h2 := (gap_cube.pow n).primitive_mul (by decide) ((gap_norm D).pow b)
    rw [he, coeff_one, ite_eq_right (by decide), f₁, g₁] at h1
    rw [he, f₂, g₂, add_zero] at h2
    rw [show primitive 18 (1 : K⟦X⟧) = 0 by simp [primitive]] at h2
    rwa [← h2, zero_add, eq_comm] at h1
  have hn := (CharP.cast_eq_zero_iff K 3 b).not.mpr hb
  exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn))

/-- No nonzero rational exponent with denominator prime to three makes the
physical norm trivial in residue. -/
theorem not_target_one : ¬Target (1 : K⟦X⟧) := by
  rintro ⟨a,b,ha,_,he⟩
  have h : reducedPressure K ^ a = 1 := by simpa using he
  have hc : constantCoeff (reducedPressure K) = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact gap_lambda.1
  have ho := Euler.order_pow_sub_one 3 hc ha
  have hl : (reducedPressure K - 1).order = 6 := Euler.pressureUnit_order K
  rw [h, sub_self, order_zero, hl, nsmul_eq_mul] at ho
  exact (ENat.natCast_ne_top (3 ^ a.factorization 3 * 6)) (by simpa using ho.symm)

/-- The limiting norm cannot be the physical norm on the C=R=0 stratum. -/
theorem not_target_normModel (D : K) : ¬ Target (normModel D) := by
  rintro h
  obtain ⟨_,_,_,hb,he⟩ := id h
  obtain rfl := obstruction hb he
  have hn : normModel (0 : K) = 1 := by simp [normModel]
  rw [hn] at h
  exact not_target_one h

theorem normModel_ne_one {D : K} (hd : D ≠ 0) : normModel D ≠ 1 := by
  intro h
  have hc := (jet_norm D).1
  rw [h, coeff_one, ite_eq_right (by decide)] at hc
  exact neg_ne_zero.mpr (pow_ne_zero 9 hd) hc.symm

end Turns.Reversal.Straight
