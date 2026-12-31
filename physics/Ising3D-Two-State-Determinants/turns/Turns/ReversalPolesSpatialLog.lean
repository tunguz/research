import Turns.AxisLog

/-!
# Logarithms under a homomorphism preserving positive order

The images of coefficients may be series. We use the finite logarithm
polynomial modulo each power of X, so no continuity assumption or
interchange of infinite sums is needed.
-/
noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A map preserving the ideal (X) preserves all its powers. -/
theorem map_order (ψ : R⟦X⟧ →+* S⟦X⟧) (hψ : constantCoeff (ψ X) = 0)
    {n : ℕ} {f : R⟦X⟧} (hf : X^n ∣ f) : X^n ∣ ψ f := by
  have h := map_dvd ψ hf
  rw [map_pow] at h
  exact dvd_trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hψ) n) h

variable [Algebra ℚ R] [Algebra ℚ S]

def logPoly (g : R⟦X⟧) (n : ℕ) :=
  ∑ m ∈ range n, C (algebraMap ℚ R (-1 / (m : ℚ))) * g^m

theorem logPoly_order {g : R⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    X^n ∣ logOf (1-g) - logPoly g n := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,sub_eq_zero,Axis.coeff_log_complement _ hg,logPoly,map_sum]
  simp only [coeff_C_mul]
  refine sum_subset (range_mono hi) ?_
  intro m _ hm
  have h : i < m := by simp only [mem_range] at hm; omega
  rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) m) i h,mul_zero]

theorem map_logPoly (ψ : R⟦X⟧ →+* S⟦X⟧) (g : R⟦X⟧) (n : ℕ) :
    ψ (logPoly g n) = logPoly (ψ g) n := by
  have h : ψ.comp (C.comp (algebraMap ℚ R)) = C.comp (algebraMap ℚ S) :=
    RingHom.ext_rat _ _
  have hq (q : ℚ) : ψ (C (algebraMap ℚ R q)) = C (algebraMap ℚ S q) :=
    DFunLike.congr_fun h q
  simp only [logPoly,map_sum,map_mul,hq,map_pow]

theorem log_comm (ψ : R⟦X⟧ →+* S⟦X⟧) (hψ : constantCoeff (ψ X) = 0)
    (f : R⟦X⟧) (hf : constantCoeff f = 1) : ψ (logOf f) = logOf (ψ f) := by
  have hg : constantCoeff (1-f) = 0 := by rw [map_sub,map_one,hf,sub_self]
  have hg' : constantCoeff (ψ (1-f)) = 0 := by
    apply X_dvd_iff.mp
    simpa only [pow_one] using map_order ψ hψ (n:=1) (by simpa only [pow_one] using
      (X_dvd_iff.mpr hg : X ∣ 1-f))
  ext1 n
  have ha := X_pow_dvd_iff.mp (map_order ψ hψ (logPoly_order hg (n+1))) n (by omega)
  have hb := X_pow_dvd_iff.mp (logPoly_order hg' (n+1)) n (by omega)
  rw [sub_sub_cancel, map_sub, map_logPoly, map_sub, sub_eq_zero] at ha
  rw [map_sub ψ, map_one, sub_sub_cancel, map_sub, sub_eq_zero] at hb
  rw [map_sub ψ, map_one] at ha
  exact ha.trans hb.symm

end Turns.Reversal.Spatial
