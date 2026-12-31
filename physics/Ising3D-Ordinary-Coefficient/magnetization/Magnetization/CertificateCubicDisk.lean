import Magnetization.CertificateModel
import Magnetization.CertificateClusters

/-!
# Complex temperature on every finite cubic subvolume

A volume is any nonempty finite subset of the cubic lattice. Missing neighbours
carry the plus exterior spin. The two conclusions in Section 4 concern the
normalized coefficients of z Q'/Q and the open activity disk.
-/

noncomputable section

namespace Magnetization.Certificate

open Ising3D Polynomial Real Outer

/-- The activity polynomial on a finite set of sites, at a fixed complex
temperature. Each subset contributes one term with exponent 3|S| − |E(S)|. -/
def activity (A : Finset Site) (Y : ℂ) : ℂ[X] :=
  (Inner.boxQ A).map (eval₂RingHom (Int.castRingHom ℂ) Y)

lemma induced_activity (A : Finset Site) (Y : ℂ) :
    specialized (Inner.cubic.induce (A : Set Site)) Y = activity A Y := by
  apply Polynomial.funext
  intro z
  change Qeval (Inner.cubic.induce (A : Set Site)) z Y = _
  rw [induced_Qeval, activity, Inner.boxQ_eval]

/-- The paper's uⱼ = j [zʲ] log Q / |A|, written with the formal Euler derivative. -/
def frequency (A : Finset Site) (j : ℕ) (Y : ℂ) :=
  IsingGalois.logDerivCoeff (activity A Y) j / (A.card : ℂ)

/-- Both finite-volume estimates of the complex-temperature theorem. -/
theorem cubic_disk {A : Finset Site} (hA : A.Nonempty)
    {Y : ℂ} (hY : ‖Y‖ < 1) :
    (∀ j : ℕ, 0 < j → ‖frequency A j Y‖ ≤ exp (0.99 * j * diskGrowth Y)) ∧
    ∀ z : ℂ, ‖z‖ < exp (-(0.99 * diskGrowth Y)) → (activity A Y).eval z ≠ 0 := by
  obtain ⟨hu, hz⟩ := cubic_of_clusters Inner.cubic_estimates hA hY
  constructor
  · intro j hj
    have hh := hu j hj
    rw [freq_eval, induced_activity, mul_comm, ← div_eq_mul_inv] at hh
    have hv : Fintype.card (A : Set Site) = A.card := Fintype.card_coe A
    rw [hv] at hh
    exact hh
  · intro z h
    rw [← induced_activity]
    exact hz z h

end Magnetization.Certificate
