import Turns.ReversalMixedWeighted

/-!
# The third projected Euler coefficient

The factor three from the Euler derivative cancels exactly before
reduction. We need no specialization of a divided derivative and
use the unreduced integral primitive in the twice-active sector.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Projection Decay.PoleGroup PowerSeries

variable {R k : Type*} [CommRing R] [IsDomain R] [CharZero R] [Field k] [CharP k 3]

theorem cubic_projection (φ : R →+* k) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    {M B : R} (hb : φ B ≠ 0) (hc : φ M-φ B ≠ 0)
    {z j₀ j₁ j₂ j₃ G L : PowerSeries R}
    (hs : Sector M B j₀ j₁ j₂ j₃) (hd : -6*z = total j₀ j₁ j₂ j₃)
    (hg : G ∈ (ofResidue φ units hc).split.ambient)
    (hl : euler L ∈ (ofResidue φ units hc).split.left)
    (he₂ : j₂ = euler G) (he₃ : j₃ = euler L) (ht : φ (coeff 3 L) = -2) :
    φ (coeff 3 ((ofResidue φ units hc).split.part z)) = 8 := by
  let A := ofResidue φ units hc
  let P := A.split.part
  obtain ⟨w,_,hw,hz⟩ := hs.divided φ units hb hc (hs.ambient_div φ units hc hd) hd
  have hL : P j₃ = euler L := A.part_of_split hl
    (by rw [he₃,sub_self]; exact A.split.right.zero_mem)
  have hG : P j₂ = euler (P G) := by rw [he₂]; exact A.part_euler hg
  change 3*w = -4*P j₃ at hw
  change P z = -2*P j₂+w at hz
  change φ (coeff 3 (P z)) = 8
  rw [hL] at hw
  rw [hG] at hz
  have he := congrArg (coeff 3) hw
  rw [coeff_ofNat_mul,neg_mul,map_neg,coeff_ofNat_mul,euler_coeff,Nat.cast_ofNat] at he
  have he' : coeff 3 w = -4*coeff 3 L := by
    apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
    linear_combination he
  rw [hz,map_add,neg_mul,map_neg,coeff_ofNat_mul,euler_coeff,Nat.cast_ofNat,he']
  simp only [map_add,map_neg,map_mul,map_ofNat,char_three,ht]
  ring

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} {x : RepeatScaled c K} {e t : integers K}

theorem primitive_ambient (D : LeadingFamily x (p x) 1 e t)
    (hc : residue x.M-residue x.B ≠ 0)
    {G : PowerSeries (integers K)}
    (hg : PowerSeries.map (integers K).subtype G = D.expansion (face 3) 2) :
    G ∈ (ofResidue residue unit_lift hc).split.ambient := by
  let f := fun n : ℕ => if n = 2 then G else 0
  have hs : Sector x.M x.B (f 0) (f 1) (f 2) (f 3) := by
    apply Reversal.ProjectionMoments.Pole.sector_of_map
      (f := f) (integers K).subtype (integers K).subtype_injective
    intro m hm
    unfold f
    split
    next h => subst m; rw [hg]; exact D.denominator (face 3) 2 hm
    next =>
      rw [map_zero]
      simpa using (Decay.Localized.polynomial
        (A := Reversal.ProjectionMoments.Pole.D (x.M:K) (x.B:K) m) 0)
  exact (hs.ambient residue unit_lift hc).2.1

theorem primitive_euler (D : LeadingFamily x (p x) 1 e t)
    {m : ℕ} (hm : m ≤ 3) {G : PowerSeries (integers K)}
    (hg : PowerSeries.map (integers K).subtype G = D.expansion (face 3) m) :
    D.j (face 3) m = euler G := by
  apply PowerSeries.map_injective (integers K).subtype (integers K).subtype_injective
  rw [D.euler _ _ hm,← hg]
  change euler _ = _
  ext1 n
  rw [euler_coeff,coeff_map,coeff_map,euler_coeff,map_mul,map_natCast]

end Turns.ReversalMixed
