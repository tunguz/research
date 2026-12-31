import Turns.EulerBound
import Turns.PressureEuler

/-!
# The straight residue at unit scale

A match with the actual reduced pressure forces unbounded denominators along
`4 * 3 ^ r`. This contradicts the uniform logarithm bound when the quotient
by the straight factors differs from one by a uniformly small series.
-/

namespace Turns.Euler
open PowerSeries

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [CharZero K]

/-- A prime-to-three integer can be cancelled modulo every power of three,
including in a ramified extension. -/
private theorem cast_coprime {z : ℤ} (hz : ¬(3 : ℤ) ∣ z) (r : ℕ) :
    IsCoprime ((3 : R) ^ r) (z : R) := by
  have h : IsCoprime (3 : ℤ) z :=
    Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun hd => hz (Int.natAbs_dvd_natAbs.mp hd)))
  have hc : IsCoprime (3 : R) (z : R) := by
    simpa using h.map (Int.castRingHom R)
  exact hc.pow_left

private theorem separated [IsHausdorff (Ideal.span {(3 : R)}) R]
    (x : R) (hx : ∀ r : ℕ, (3 : R) ^ r ∣ x) : x = 0 := by
  let I := Ideal.span {(3 : R)}
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro r
  have h : Ideal.Quotient.mk (I ^ r) x = Ideal.Quotient.mk (I ^ r) 0 := by
    rw [Ideal.Quotient.eq, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hx r
  simpa using! h

omit [CharZero K] in
/-- At a unit scale `s` even the indicated subsequence of pressure rows is
incompatible with a common denominator. We take `q = -6 Q` in the notation of
the cyclic argument, so that `n L_n = q z_n s^n`. No integrality of `q` is assumed. -/
theorem pressure_unbounded [IsHausdorff (Ideal.span {(3 : R)}) R]
    (ι : R →+* K) (hi : Function.Injective ι)
    {s : R} (hs : IsUnit s) {q : K} (hq : q ≠ 0) (L : ℕ → K)
    (hm : ∀ n : ℕ, 4 ≤ n → Even n →
      (n : K) * L n = q * (Pressure.z n : K) * ι s ^ n)
    {a : R} (ha : a ≠ 0) (hb : ∀ n, ι a * L n ∈ ι.range) :
    False := by
  have hz : Pressure.z 4 = 1 := by
    have h := Pressure.V_four
    rw [Pressure.V] at h
    omega
  obtain ⟨b, hb4⟩ := RingHom.mem_range.mp (hb 4)
  obtain ⟨u, hu⟩ := (hs.pow 4).exists_right_inv
  let t : R := (4 : R) * b * u
  have ht : ι t = ι a * q := by
    have h4 := hm 4 le_rfl (by decide)
    rw [hz, Int.cast_one, mul_one] at h4
    have hinv : ι s ^ 4 * ι u = 1 := by rw [← map_pow, ← map_mul, hu, map_one]
    unfold t
    rw [map_mul, map_mul, map_ofNat, hb4]
    calc
      _ = ι a * ((4 : ℕ) : K) * L 4 * ι u := by simp only [Nat.cast_ofNat]; ring
      _ = ι a * q * (ι s ^ 4 * ι u) := by rw [mul_assoc (ι a) _ (L 4), h4]; ring
      _ = _ := by rw [hinv, mul_one]
  have ht0 : t = 0 := by
    apply separated
    intro r
    let n := 4 * 3 ^ r
    have hn : 4 ≤ n := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have he : Even n := (by decide : Even 4).mul_right _
    obtain ⟨b', hb'⟩ := RingHom.mem_range.mp (hb n)
    have heq : (n : R) * b' = t * (Pressure.z n : R) * s ^ n := by
      apply hi
      rw [map_mul, map_mul, map_mul, map_natCast, map_intCast, map_pow, ht, hb',
        mul_left_comm, hm n hn he]
      ring
    have hd : (3 : R) ^ r ∣ t * (Pressure.z n : R) * s ^ n := by
      rw [← heq]
      apply dvd_mul_of_dvd_left
      rw [show (n : R) = (4 : R) * 3 ^ r by simp [n]]
      exact dvd_mul_left _ _
    exact (cast_coprime (R := R) (Pressure.z_unit r) r).dvd_of_dvd_mul_right
      ((hs.pow n).dvd_mul_right.mp hd)
  have ha' : ι a ≠ 0 := fun h => ha (hi (h.trans (map_zero ι).symm))
  exact mul_ne_zero ha' hq (by rw [← ht, ht0, map_zero])

/-- Apply the obstruction directly to the projected logarithm after removal
of the straight factors. Here `A - 1` is uniformly small and `ψ` is the
linear projection, such as taking the constant Laurent coefficient. -/
theorem straight_unit_no_match [IsDomain R] [IsHausdorff (Ideal.span {(3 : R)}) R]
    {T S : Type*} [CommRing T] [Algebra R T] [CommRing S] [Algebra ℚ S]
    (ι : R →+* K) (hi : Function.Injective ι) (j : T →+* S)
    (φ : T →ₗ[R] R) (ψ : S →ₗ[ℚ] K) (hproj : ∀ a, ψ (j a) = ι (φ a))
    (hun : ∀ n : ℕ, ¬3 ∣ n → IsUnit (n : R))
    {π : R} (hπ : π ≠ 0) {e : ℕ} (he : (3 : R) ∣ π ^ e)
    {A : PowerSeries S} (hA : constantCoeff A = 1)
    {B : PowerSeries T} (hB : A - 1 = PowerSeries.map j (π • B))
    {s : R} (hs : IsUnit s) {q : K} (hq : q ≠ 0)
    (hm : ∀ n : ℕ, 4 ≤ n → Even n →
      (n : K) * ψ (coeff n (logOf A)) = q * (Pressure.z n : K) * ι s ^ n) :
    False := by
  obtain ⟨c, hc⟩ := bounded_projected_log ι j φ ψ hproj hun he hA hB
  exact pressure_unbounded ι hi hs hq (fun n => ψ (coeff n (logOf A))) hm (pow_ne_zero c hπ) hc

end Turns.Euler
