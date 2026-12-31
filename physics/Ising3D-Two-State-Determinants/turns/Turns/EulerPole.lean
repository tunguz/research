import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Choose

/-!
# The Euler-factor obstruction at a pole

For a product of factors `1 - α d * t^d`, the negative logarithmic derivative
multiplied by `t` has coefficients `poleGhost α n`. If these tend to zero
p-adically, every factor reduces to one in any reduced residue ring over `p`.
No choice of a uniformizer or ramification degree is needed.
-/

namespace Turns.Euler

variable {R : Type*} [CommRing R] {p : ℕ}

/-- The ghost coefficients of a product with one parameter in each degree. -/
def poleGhost (α : ℕ → R) (n : ℕ) : R :=
  ∑ d ∈ n.divisors, (d : R) * α d ^ (n / d)

/-- The prime-to-`p` part of a divisor of `D * p^r` divides the prime-to-`p`
part of `D`. Thus a divisor larger than `D` has strictly larger valuation. -/
private theorem extra_power {d D r : ℕ} (hp : p.Prime) (hD : 0 < D)
    (hd : d ∣ D * p ^ r) (h : D < d) :
    p ^ (D.factorization p + 1) ∣ d := by
  have hc := Nat.ordCompl_dvd_ordCompl_of_dvd hd p
  rw [Nat.mul_comm D _, Nat.ordCompl_self_pow_mul _ _ hp] at hc
  apply (hp.pow_dvd_iff_le_factorization (hD.trans h).ne').mpr
  by_contra! hle
  have hpow : p ^ d.factorization p ∣ p ^ D.factorization p :=
    pow_dvd_pow _ (by omega)
  have hdiv : d ∣ D := by
    simpa only [Nat.ordProj_mul_ordCompl_eq_self] using mul_dvd_mul hpow hc
  exact h.not_ge (Nat.le_of_dvd hD hdiv)

/-- At the precision one beyond `v_p(D)`, the term indexed by `D` survives
along the ray `D * p^r` unless the parameter in degree `D` is small. -/
theorem small_of_poleGhost_ray (hp : p.Prime) (hreg : IsLeftRegular (p : R))
    (α : ℕ → R) {D : ℕ} (hD : 0 < D)
    (earlier : ∀ d < D, 0 < d → ∃ m : ℕ, (p : R) ∣ α d ^ m)
    (h : ∀ B : ℕ, ∃ r ≥ B, (p : R) ^ (D.factorization p + 1) ∣
      poleGhost α (D * p ^ r)) :
    ∃ m : ℕ, (p : R) ∣ α D ^ m := by
  let k := D.factorization p + 1
  choose! m hm using earlier
  -- One exponent bound suffices for all proper predecessors.
  let B := (Finset.range D).sup (fun d => m d * k)
  obtain ⟨r, hr, hghost⟩ := h B
  let n := D * p ^ r
  have hmem : D ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hD (pow_pos hp.pos r)).ne'⟩
  have hrest : (p : R) ^ k ∣
      ∑ d ∈ n.divisors.erase D, (d : R) * α d ^ (n / d) := by
    refine Finset.dvd_sum fun d hd => ?_
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd0 := Nat.pos_of_mem_divisors hd
      have hbound : m d * k ≤ B := Finset.le_sup (f := fun i => m i * k)
        (Finset.mem_range.mpr hlt)
      have hpow : m d * k ≤ n / d := by
        apply (Nat.le_div_iff_mul_le hd0).mpr
        rw [Nat.mul_comm _ d]
        exact Nat.mul_le_mul hlt.le ((hbound.trans hr).trans (Nat.lt_pow_self hp.one_lt).le)
      apply dvd_mul_of_dvd_right _ _
      have hsmall := pow_dvd_pow_of_dvd (hm d hlt hd0) k
      rw [← pow_mul] at hsmall
      exact hsmall.trans (pow_dvd_pow _ hpow)
    · have hlarge := extra_power hp hD (Nat.mem_divisors.mp hd).1 hgt
      apply dvd_mul_of_dvd_left _ _
      simpa only [Nat.cast_pow] using (Nat.cast_dvd_cast (α := R) hlarge)
  have hterm : (p : R) ^ k ∣ (D : R) * α D ^ (n / D) := by
    change (p : R) ^ k ∣ ∑ d ∈ n.divisors, (d : R) * α d ^ (n / d) at hghost
    rw [← Finset.sum_erase_add _ _ hmem] at hghost
    simpa only [add_sub_cancel_left] using dvd_sub hghost hrest
  -- Cancel the p-part, then remove the coprime part by Bézout.
  refine ⟨n / D, (Nat.coprime_ordCompl hp hD.ne').cast.dvd_of_dvd_mul_left ?_⟩
  apply ((hreg.pow (D.factorization p)).dvd_cancel_left).mp
  rw [← pow_succ, ← mul_assoc, ← Nat.cast_pow p (D.factorization p), ← Nat.cast_mul,
    Nat.ordProj_mul_ordCompl_eq_self]
  exact hterm

/-- If the ghost coefficients tend to zero in the p-adic topology, each
parameter lies in the radical of the principal ideal `(p)`. -/
theorem small_of_poleGhost_decay [IsDomain R] (hp : p.Prime) (hp0 : (p : R) ≠ 0)
    (α : ℕ → R) (h : ∀ k : ℕ, ∃ N, ∀ n ≥ N, (p : R) ^ k ∣ poleGhost α n)
    (D : ℕ) (hD : 0 < D) :
    ∃ m : ℕ, (p : R) ∣ α D ^ m := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    apply small_of_poleGhost_ray hp (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hp0)
      α hD ih
    intro B
    obtain ⟨N, hN⟩ := h (D.factorization p + 1)
    refine ⟨max N B, le_max_right _ _, hN _ ?_⟩
    exact (le_max_left N B).trans
      ((Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_mul_of_pos_left _ hD))

/-- In particular none of the factors can contribute a nonconstant term
after reduction to a residue field of characteristic `p`. -/
theorem reduction_of_poleGhost_decay [IsDomain R] (hp : p.Prime) (hp0 : (p : R) ≠ 0)
    (α : ℕ → R) (h : ∀ k : ℕ, ∃ N, ∀ n ≥ N, (p : R) ^ k ∣ poleGhost α n)
    {S : Type*} [CommRing S] [IsReduced S] (ρ : R →+* S) (hρ : ρ p = 0)
    (D : ℕ) (hD : 0 < D) :
    ρ (α D) = 0 := by
  obtain ⟨m, b, heq⟩ := small_of_poleGhost_decay hp hp0 α h D hD
  apply eq_zero_of_pow_eq_zero (n := m)
  rw [← map_pow, heq, map_mul, hρ, zero_mul]

end Turns.Euler
