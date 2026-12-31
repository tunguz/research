import Turns.ReversalPolesMixedRows
import Turns.ReversalProjectionJet
import Turns.ReversalDecaySector
import Turns.ReversalProjectionRows
import Turns.ReversalDecayJet
import Turns.ReversalDecayDenominator

/-!
# Leading equations from a mixed chart before projection

The three indices count powers of the common amplitude of p,E,q,
the radial variable ρ and the remaining small coordinate ℓ. No
regularity of the leading fractions, vanishing of the projection, or
uniform separation of parameter valuations is part of the input.
-/

noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Projection Filter Topology Decay.PoleGroup
open scoped PowerSeries Polynomial

abbrev Multi := ℕ × ℕ × ℕ
def face (n : ℕ) : Multi := (n,0,0)

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] {c : ℚ}

def amplitude (x : RepeatScaled c K) (χ : integers K) (i : Multi) :=
  χ ^ i.1 * (x.ρ ^ i.2.1 * l x ^ i.2.2)

def mass (x : RepeatScaled c K) (χ : integers K) (i : Multi) :=
  (integers K).subtype (amplitude x χ i)

@[simp] theorem mass_face (x : RepeatScaled c K) (χ : integers K) (n : ℕ) :
    mass x χ (face n) = (χ:K)^n := by simp [mass,face,amplitude]

theorem mass_vanish (x : RepeatScaled c K) {χ : integers K} (hχ : residue χ = 0) :
    Tendsto (mass x χ) cofinite (𝓝 0) := by
  have hl : residue (l x) = 0 := by simp [l,x.i_eq,x.rho_small]
  have hg (z : integers K) (hz : residue z = 0) :
      Summable (fun i : ℕ => ‖(z:K)^i‖) := by
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) ((valnorm_lt _).mp hz)

  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := (hg _ hχ).mul_norm ((hg _ x.rho_small).mul_norm (hg _ hl))
  simpa [mass,amplitude] using hs.tendsto_cofinite_zero

theorem small_mass (x : RepeatScaled c K) {χ : integers K}
    (hn : χ ≠ 0) (hχ : residue χ = 0)
    {n : ℕ} {i : Multi} (hi : i ≠ face n)
    (hw : ‖mass x χ (face n)‖ ≤ ‖mass x χ i‖) : i.1 < n := by
  by_contra! h
  have h0 : (χ:K) ≠ 0 := fun he => hn (Subtype.ext he)
  have hlt := (valnorm_lt _).mp hχ
  have hl : residue (l x) = 0 := by simp [l,x.i_eq,x.rho_small]
  have hlt' := (valnorm_lt _).mp hl
  have hlt'' := (valnorm_lt _).mp x.rho_small
  rw [mass_face,norm_pow] at hw
  have hm : ‖mass x χ i‖ =
      ‖(χ:K)‖ ^ i.1 * (‖(x.ρ:K)‖ ^ i.2.1 * ‖(l x:K)‖ ^ i.2.2) := by
    simp [mass,amplitude,norm_mul,norm_pow]
  have hr := pow_le_one₀ (norm_nonneg _) hlt''.le (n:=i.2.1)
  have ht := pow_le_one₀ (norm_nonneg _) hlt'.le (n:=i.2.2)
  rw [hm] at hw
  rcases h.eq_or_lt with rfl|h'
  · have he : ‖(x.ρ:K)‖ ^ i.2.1 * ‖(l x:K)‖ ^ i.2.2 < 1 := by
    
      by_cases h₁ : i.2.1 = 0
      · rw [h₁,pow_zero,one_mul]
        apply pow_lt_one₀ (norm_nonneg _) hlt'
        intro h₂
        apply hi
        exact Prod.ext rfl (Prod.ext h₁ h₂)
      exact (mul_le_of_le_one_right (by positivity) ht).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hlt'' h₁)
    exact hw.not_gt (mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr h0) _) he)
  · exact hw.not_gt ((mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (by positivity) ht).trans hr)).trans_lt
        (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr h0) hlt h'))

/-- The data here live before reduction and before projection. The rational
functions are over the coefficient field. Only their Euler derivatives and
the normalized total have integral coefficients. -/
structure LeadingFamily (x : RepeatScaled c K) (χ P E Q : integers K) where
  expansion : Multi → ℕ → PowerSeries K
  j : Multi → ℕ → PowerSeries (integers K)
  actual : ∀ i m, expansion i m = Mixed.row (x.M:K) x.B P E Q m (i.1,i.2.2,i.2.1)
  half : integers K
  half_eq : 2*half = 1
  first_coord : p x = χ*P
  second_coord : x.E = χ*E
  third_coord : q x = χ*Q
  denominator : ∀ i, ∀ m ≤ 3,
    Decay.Localized (Reversal.ProjectionMoments.Pole.D (x.M:K) (x.B:K) m) (expansion i m)
  euler : ∀ i, ∀ m ≤ 3, PowerSeries.map (integers K).subtype (j i m) =
    PowerSeries.X * PowerSeries.derivative (expansion i m)
  divided : ∀ i, -6*Raw.normalized half x.M x.B P E Q i = total (j i 0) (j i 1) (j i 2) (j i 3)
  order : ∀ i, ∀ m ≤ 3, i.1 < m → expansion i m = 0
  linear : expansion (face 1) 1 * ↑(factor (x.M:K)) =
    (↑(-(Polynomial.X*Polynomial.C (P:K) - Polynomial.C (2*(E:K))*Polynomial.X^2) :
      K[X]) : K⟦X⟧)
  square : expansion (face 2) 2 *
      ↑((factor ((x.M:K) - x.B)*factor ((x.M:K) + x.B))^2 : K[X]) =
    (↑(-Polynomial.X^2 * numerator (x.M:K) x.B P E Q ^ 2 : K[X]) : K⟦X⟧)

variable {x : RepeatScaled c K} {χ P E Q : integers K}

def LeadingFamily.z (h : LeadingFamily x χ P E Q) : Multi → PowerSeries (integers K) :=
  Raw.normalized h.half x.M x.B P E Q

theorem LeadingFamily.trace (h : LeadingFamily x χ P E Q) (n : ℕ) (hn : 0 < n) :
    HasSum (fun i => mass x χ i * (integers K).subtype (PowerSeries.coeff n (h.z i)))
      (MvPolynomial.eval₂Hom (Int.castRingHom K) (compressed x.U x.V x.W)
        (reduced (2*n)) / (2*(x.ρ:K)^n)) :=
  Raw.trace h.half_eq h.first_coord h.second_coord h.third_coord n hn

theorem LeadingFamily.sector (h : LeadingFamily x χ P E Q) (i : Multi) :
    Sector x.M x.B (h.j i 0) (h.j i 1) (h.j i 2) (h.j i 3) := by
  apply Reversal.ProjectionMoments.Pole.sector_of_map
    (f := h.j i) (integers K).subtype (integers K).subtype_injective
  intro m hm
  rw [h.euler i m hm]
  exact (h.denominator i m hm).euler

theorem LeadingFamily.zero (h : LeadingFamily x χ P E Q) (i : Multi) (m : ℕ)
    (hm : m ≤ 3) (ho : i.1 < m) : h.j i m = 0 := by
  apply PowerSeries.map_injective (integers K).subtype (integers K).subtype_injective
  rw [h.euler i m hm,h.order i m hm ho,map_zero,map_zero,mul_zero]

def LeadingInput (x : RepeatScaled c K) : Prop :=
  residue x.B ≠ 0 → ∀ χ P E Q : integers K, χ ≠ 0 → residue χ = 0 →
    p x = χ*P → x.E = χ*E → q x = χ*Q →
    (residue P ≠ 0 ∨ residue E ≠ 0 ∨ residue Q ≠ 0) →
    Nonempty (LeadingFamily x χ P E Q)


variable [CompleteSpace K]

theorem LeadingInput.initial {x : RepeatScaled c K} (h₃ : ‖(3:K)‖ < 1) (hi : LeadingInput x) :
    residue x.B ≠ 0 → ∀ χ P E Q : integers K, χ ≠ 0 → residue χ = 0 →
    p x = χ*P → x.E = χ*E → q x = χ*Q →
    (residue P ≠ 0 ∨ residue E ≠ 0 ∨ residue Q ≠ 0) →
    Projection.Initial (residue x.M) (residue x.B) (residue P) (residue E) (residue Q) := by
  let _ := residue_char h₃
  intro hb χ P E Q hn hχ hp he hq hu
  obtain ⟨D⟩ := hi hb χ P E Q hn hχ hp he hq hu
  have hs (n : ℕ) (hn : 0 < n) :
      HasSum (fun i => mass x χ i * (integers K).subtype (PowerSeries.coeff n (D.z i)))
        (((c:K)/2) * Pressure.z (2*n) * x.y^n) := by
    have hi := D.trace n hn
    rw [x.rows.equation _ (by omega)] at hi
    rw [x.y_eq,div_pow,← pow_mul]
    convert hi using 1
    ring
  have hint : ∀ a, ‖(integers K).subtype a‖ ≤ 1 := fun a => a.property
  let S := SectorSeries.ofTraces (integers K).subtype residue unit_lift hint
    (w := amplitude x χ) x.y_small (mass_vanish x hχ) D.sector D.divided hs

  obtain ⟨f,g,hf,hg⟩ := Jet.solutions (residue x.M) (residue x.B) (residue P)
    (residue E) (residue Q)
  have hnon (n : ℕ) : S.w (face n) ≠ 0 := by
    change mass x χ (face n) ≠ 0
    rw [mass_face]
    exact pow_ne_zero _ (fun e => hn (Subtype.ext e))
  refine S.initial hint (fun a => (valnorm_lt a).mpr) hb (hnon 1) (hnon 2)
    (fun i hi' hw => D.zero i 1 (by decide) (small_mass x hn hχ hi' hw))
    (fun i hi' hw => D.zero i 2 (by decide) (small_mass x hn hχ hi' hw)) ?_
    hf hg ?_ ?_
  case refine_2 =>
    have ht := Mixed.linear_of_lift (integers K).subtype residue (integers K).subtype_injective
      (M := x.M) (P := P) (E := E) D.linear (D.euler (face 1) 1 (by decide))
    exact ht.eq (Jet.units _) hf
  case refine_3 =>
    have ht := Mixed.square_of_lift (integers K).subtype residue (integers K).subtype_injective
      (M := x.M) (B := x.B) (P := P) (E := E) (Q := Q) D.square (D.euler (face 2) 2 (by decide))
    apply ht.eq _ hg
    rw [Polynomial.coe_pow,Polynomial.coe_mul]
    exact ((Jet.units _).mul (Jet.units _)).pow _
  intro i hw
  apply D.zero _ _ (by decide)
  by_cases hh : i = face 2
  · rw [hh]; decide
  · exact (small_mass x hn hχ hh hw).trans (by decide)

end Turns.ReversalMixed
