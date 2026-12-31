import Turns.CycleBothTensor

/-!
# The complete two-unit reversal case

At each precision the non-straight discrepancy is nilpotent. Its
geometric inverse is thus a single *finite* sum valid at all orders.
Projection against opposite phases gives a rational function bounded at
infinity, while decay forces a polynomial. Separatedness then kills
every positive coefficient in the initial ring.
-/
noncomputable section
namespace Turns.CycleBoth
open PowerSeries Decay
open Walk (Laurent Site)
open ReversalTensor (series restore IsStraight constant_series map_series map_restore)

variable {R : Type*} [CommRing R]

theorem Generated.logDer_of_tracked {D P S : (Laurent R)⟦X⟧}
    (hc : constantCoeff P = 1) (ht : Tracked D P) (hi : D * S = 1)
    (hn : IsNilpotent (P-S)) : Generated (logDer P) := by
  have hy : IsNilpotent (1 - D*P) := by
    rw [← hi, ← mul_sub, ← neg_sub]
    obtain ⟨m, hm⟩ := hn.neg
    exact ⟨m, by rw [mul_pow, hm, mul_zero]⟩
  have h : D*P * (S * invOfUnit P 1) = 1 := by
    rw [mul_mul_mul_comm, hi, one_mul, mul_invOfUnit _ _ hc]
  have hg := ht.2.mul (ht.1.inv_mul hy h)
  rw [mul_mul_mul_comm, hi, one_mul] at hg
  exact hg

theorem logDer_generated (r : Fin 8 → R)
    (hs : IsStraight ((Ideal.Quotient.mk (nilradical R)) ∘ r)) (u v : R)
    (ha : r 0 = u+v) (hd : r 3 = u*v) (hu : IsUnit u) (hv : IsUnit v) :
    Generated (logDer (series (restore r))) := by
  have ht := track_tensor hu hv (restore r)
  have hn := perturb_nil r hs
  rw [ha, hd] at hn
  exact Generated.logDer_of_tracked (constant_series _) ht (allAxes_straight _ _) hn

theorem map_ct_logDer {B : Type*} [CommRing B] (φ : R →+* B) (r : Fin 8 → R) :
    PowerSeries.map φ (ct (logDer (series (restore r)))) =
      ct (logDer (series (restore (φ ∘ r)))) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, coeff_ct, coeff_ct, ← AddMonoidAlgebra.coeff_mapRingHom, ← coeff_map,
    map_logDer _ _ (constant_series _), map_series, map_restore]

theorem backward_zero {k : Type*} [Field k] (I : Ideal R) [IsHausdorff I R] (ρ : R →+* k)
    (hρ : ∀ x, ρ x = 0 → x ∈ I.radical) (r : Fin 8 → R) (hs : IsStraight (ρ ∘ r))
    (u v : R) (ha : r 0 = u+v) (hd : r 3 = u*v) (hu : IsUnit u) (hv : IsUnit v)
    (hdec : Decays I (ct (logDer (series (restore r)))))
    (n : ℕ) (hn : 0 < n) : coeff n (ct (logDer (series (restore r)))) = 0 := by
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro d
  let π := Ideal.Quotient.mk (I ^ d)
  have hπ : ∀ x, ρ x = 0 → IsNilpotent (π x) := by
    intro x hx
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hρ x hx)
    refine ⟨m * d, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_mul]
    exact Ideal.pow_mem_pow hm _
  have hs' := isStraight_reduce ρ r hs π hπ
  obtain ⟨p,q,he,hdeg,hq⟩ := (logDer_generated (π ∘ r) hs' (π u) (π v)
    (by rw [Function.comp_apply, ha, map_add]) (by rw [Function.comp_apply, hd, map_mul])
    (hu.map π) (hv.map π)).bounded
  have hft := hdec.reduce d
  rw [map_ct_logDer] at hft
  have hc := congrArg (coeff n) (constant_of_finiteTail hft he hdeg hq)
  rw [coeff_C, ite_eq_right hn.ne'] at hc
  have h : π (coeff n (ct (logDer (series (restore r))))) = π 0 := by
    rw [← coeff_map, map_ct_logDer, hc, map_zero]
  simpa using! h
