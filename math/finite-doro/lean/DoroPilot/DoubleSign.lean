import DoroPilot.Quadratic
import DoroPilot.Generation

/-!
# Lemma 4.2 (sign twisting)

> Suppose that `U ≠ 0`, `E(U) = 0`, and both `U` and `U ⊗ k₋` are admissible.
> Then `U^G ≠ 0`.

Here `G = [G,S]` (standing assumption of Section 4).  By criterion (1), admissibility of
`U ⊗ k₋` is the norm equation with `σ` replaced by `-σ` (the operator of `τ_m` does not
involve `σ`); we take it in that form (`OpNormNeg`).
-/

namespace Doro

section LinearCore

variable {U : Type*} [AddCommGroup U]

/-- The linear-algebra core of Lemma 4.2, in the paper's notation: `Δ = R - I`, `Φ = Θ - I`,
`Δ² = Φ² = 0`, `RΘR = Θ⁻¹R⁻¹Θ⁻¹`, both `Δ` and `Φ` reverse the two `Σ`-eigenspaces, and
`Δ` is injective on `U⁻` (that is, `E(U) = 0`).  Then `ΔΦ = 0`.  (Right actions: `xΔΦ`
is `Φ (Δ x)`.) -/
theorem dphi_zero (h3 : Char3 U) (Δ Φ Rf Tf Rinv Tinv Sg : U →+ U)
    (hR : ∀ y, Rf y = y + Δ y) (hT : ∀ y, Tf y = y + Φ y)
    (hRi : ∀ y, Rinv y = y - Δ y) (hTi : ∀ y, Tinv y = y - Φ y)
    (hΔΔ : ∀ y, Δ (Δ y) = 0) (hΦΦ : ∀ y, Φ (Φ y) = 0)
    (hbraid : ∀ y, Rf (Tf (Rf y)) = Tinv (Rinv (Tinv y)))
    (hSS : ∀ y, Sg (Sg y) = y)
    (hΔneg : ∀ y, Sg y = -y → Sg (Δ y) = Δ y) (hΔpos : ∀ y, Sg y = y → Sg (Δ y) = -Δ y)
    (hΦneg : ∀ y, Sg y = -y → Sg (Φ y) = Φ y) (hΦpos : ∀ y, Sg y = y → Sg (Φ y) = -Φ y)
    (hE : ∀ y, Δ y = 0 → Sg y = -y → y = 0) :
    ∀ x, Φ (Δ x) = 0 := by
  -- expanding `RΘR = Θ⁻¹R⁻¹Θ⁻¹` gives `ΔΦΔ = -ΦΔΦ`
  have hexp : ∀ x, Δ (Φ (Δ x)) = -Φ (Δ (Φ x)) := by
    intro x
    have h := hbraid x
    simp only [hR, hT, hRi, hTi, map_add, map_sub, hΔΔ, hΦΦ] at h
    linear_combination (norm := abel) h - h3 (Δ x) - h3 (Φ x)
  -- `Δ` vanishes on `U⁺`, since it maps `U⁺` into `U⁻` and `Δ² = 0`
  have hΔ0 : ∀ z, Sg z = z → Δ z = 0 := fun z hz => hE (Δ z) (hΔΔ z) (hΔpos z hz)
  -- on `U⁻`: `xΦΔ = 0`, hence `xΔΦΔ = 0`, and injectivity gives `xΔΦ = 0`
  have hneg : ∀ y, Sg y = -y → Φ (Δ y) = 0 := by
    intro y hy
    have h1 : Δ (Φ y) = 0 := hΔ0 _ (hΦneg y hy)
    have h2 : Δ (Φ (Δ y)) = 0 := by rw [hexp, h1, map_zero, neg_zero]
    exact hE _ h2 (hΦpos _ (hΔneg y hy))
  intro x
  -- `x = x⁺ + x⁻` (characteristic three)
  have hsplit : x = -(x + Sg x) + (Sg x - x) := by linear_combination (norm := abel) h3 x
  have hp : Sg (-(x + Sg x)) = -(x + Sg x) := by rw [map_neg, map_add, hSS]; abel
  have hn : Sg (Sg x - x) = -(Sg x - x) := by rw [map_sub, hSS]; abel
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, hΔ0 _ hp, map_zero, zero_add, hneg _ hn]

end LinearCore

variable {𝔾 U : Type*} [Group 𝔾] [AddCommGroup U] (R : RightRep 𝔾 U)

/-- The norm equation for the sign twist `U ⊗ k₋`, in which `σ` acts as `-σ`. -/
def OpNormNeg (σ τ : 𝔾) (x : U) : Prop :=
  (-R.act σ x - x) + R.act τ (-R.act σ x - x) + R.act (τ * τ) (-R.act σ x - x) = 0

/-- Adding the norm equations of `U` and `U ⊗ k₋` gives `1 + τ + τ² = 0`, which is
`(τ - 1)² = 0` in characteristic three. -/
theorem sum_norms (h3 : Char3 U) (σ τ : 𝔾) (x : U) (hp : OpNorm R σ τ x)
    (hn : OpNormNeg R σ τ x) : x + R.act τ x + R.act (τ * τ) x = 0 := by
  unfold OpNorm at hp
  unfold OpNormNeg at hn
  have e : (R.act σ x - x) + (-R.act σ x - x) = x := by
    linear_combination (norm := abel) -(h3 x)
  calc x + R.act τ x + R.act (τ * τ) x
      = ((R.act σ x - x) + R.act τ (R.act σ x - x) + R.act (τ * τ) (R.act σ x - x)) +
        ((-R.act σ x - x) + R.act τ (-R.act σ x - x) + R.act (τ * τ) (-R.act σ x - x)) := by
          conv_lhs => rw [← e]
          simp only [map_add]; abel
    _ = 0 := by rw [hp, hn, add_zero]

/-- Operator facts for a rotation `r` of order three, inverted by `σ`, with `(r - 1)² = 0`. -/
theorem rot_facts (F : S3Frame 𝔾) (h3 : Char3 U) (r : 𝔾) (hr3 : r * r * r = 1)
    (hrσ : r * F.σ = F.σ * r⁻¹) (hrr : ∀ x, x + R.act r x + R.act (r * r) x = 0) :
    (∀ y, R.act r⁻¹ y = y - (R.act r y - y)) ∧
    (∀ y, R.act r (R.act r y - y) - (R.act r y - y) = 0) ∧
    (∀ y, R.act F.σ y = -y → R.act F.σ (R.act r y - y) = R.act r y - y) ∧
    (∀ y, R.act F.σ y = y → R.act F.σ (R.act r y - y) = -(R.act r y - y)) := by
  have hinv : r⁻¹ = r * r := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hr3)
  have hrr' : ∀ y, y + R.act r y + R.act r (R.act r y) = 0 := fun y => by
    rw [← R.act_mul]; exact hrr y
  have h1 : ∀ y, R.act r⁻¹ y = y - (R.act r y - y) := by
    intro y
    rw [hinv, R.act_mul]
    linear_combination (norm := abel) hrr' y - h3 y
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro y
    rw [map_sub]
    linear_combination (norm := abel) hrr' y - h3 (R.act r y)
  · intro y hy
    rw [map_sub, ← R.act_mul, hrσ, R.act_mul, hy, map_neg, h1]; abel
  · intro y hy
    rw [map_sub, ← R.act_mul, hrσ, R.act_mul, hy, h1]; abel

/-- The stabilizer of a vector, as a subgroup. -/
def RightRep.stab (z : U) : Subgroup 𝔾 where
  carrier := {g | R.act g z = z}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [R.act_mul, ha, hb]
  one_mem' := R.act_one z
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    exact R.act_inv_act a z

section DoubleSign

variable (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) (h3 : Char3 U)
  (hpos : ∀ u ∈ G, ∀ x, OpNorm R F.σ (tau F.ρ (tr F.σ u)) x)
  (hneg : ∀ u ∈ G, ∀ x, OpNormNeg R F.σ (tau F.ρ (tr F.σ u)) x)
  (hE : ∀ x, R.act F.ρ x = x → R.act F.σ x = -x → x = 0)

include hG h3 hpos hneg hE in
/-- The operator statement of Lemma 4.2: for every `m ∈ M(G)`, `ΔA = Δ`, where `A` is the
operator of `m`, and the image of `Δ` is fixed by `ρ` and `σ`. -/
theorem doublesign_core {g : 𝔾} (hg : g ∈ G) (x : U) :
    R.act (tr F.σ g) (R.act F.ρ x - x) = R.act F.ρ x - x ∧
      R.act F.ρ (R.act F.ρ x - x) = R.act F.ρ x - x ∧
      R.act F.σ (R.act F.ρ x - x) = R.act F.ρ x - x := by
  set m := tr F.σ g with hm
  set τ := tau F.ρ m with hτ
  -- the rotation `ρ` (the case `m = 1`)
  have hτ1 : tau F.ρ (tr F.σ 1) = F.ρ := by s3_simp F
  have hρρ : ∀ y, y + R.act F.ρ y + R.act (F.ρ * F.ρ) y = 0 := fun y => by
    have := sum_norms R h3 _ _ y (hpos 1 G.one_mem y) (hneg 1 G.one_mem y)
    rwa [hτ1] at this
  have hρσ : F.ρ * F.σ = F.σ * F.ρ⁻¹ := by s3_simp F
  obtain ⟨hRi, hΔΔ, hΔneg, hΔpos⟩ := rot_facts R F h3 F.ρ F.ρ_cube hρσ hρρ
  -- the rotation `τ_m`
  have hττ : ∀ y, y + R.act τ y + R.act (τ * τ) y = 0 := fun y =>
    sum_norms R h3 _ _ y (hpos g hg y) (hneg g hg y)
  have hτσ : τ * F.σ = F.σ * τ⁻¹ := by rw [hτ, hm]; s3_simp F
  obtain ⟨hTi, hΦΦ, hΦneg, hΦpos⟩ := rot_facts R F h3 τ (tau_cube F G hG hg) hτσ hττ
  -- the braid relation `RΘR = Θ⁻¹R⁻¹Θ⁻¹`, from `(ρτ_m)³ = (mρ²)³ = 1`
  have hΘ : F.ρ * τ * (F.ρ * τ) * (F.ρ * τ) = 1 := by
    have h := hG.tri g hg
    unfold TriId Norm3 at h
    rw [← h, hτ, hm]; s3_simp F
  have hbraid_elt : F.ρ * τ * F.ρ = τ⁻¹ * F.ρ⁻¹ * τ⁻¹ := by
    have h : F.ρ * τ * F.ρ * (τ * F.ρ * τ) = 1 := by rw [← hΘ]; group
    rw [eq_inv_of_mul_eq_one_left h]; group
  have hbraid : ∀ y, R.act F.ρ (R.act τ (R.act F.ρ y)) =
      R.act τ⁻¹ (R.act F.ρ⁻¹ (R.act τ⁻¹ y)) := fun y => by
    rw [← R.act_mul, ← R.act_mul, ← mul_assoc, hbraid_elt, R.act_mul, R.act_mul]
  -- the linear-algebra core
  let Δ : U →+ U := R.act F.ρ - AddMonoidHom.id U
  let Φ : U →+ U := R.act τ - AddMonoidHom.id U
  have hΔ : ∀ y, Δ y = R.act F.ρ y - y := fun y => rfl
  have hΦ : ∀ y, Φ y = R.act τ y - y := fun y => rfl
  have hΔΦ := dphi_zero h3 Δ Φ (R.act F.ρ) (R.act τ) (R.act F.ρ⁻¹) (R.act τ⁻¹) (R.act F.σ)
    (fun y => by rw [hΔ]; abel) (fun y => by rw [hΦ]; abel)
    (fun y => by rw [hΔ, hRi]) (fun y => by rw [hΦ, hTi])
    (fun y => by rw [hΔ, hΔ]; exact hΔΔ y) (fun y => by rw [hΦ, hΦ]; exact hΦΦ y)
    hbraid (fun y => by rw [← R.act_mul, F.σ_sq, R.act_one])
    (fun y hy => by rw [hΔ]; exact hΔneg y hy) (fun y hy => by rw [hΔ]; exact hΔpos y hy)
    (fun y hy => by rw [hΦ]; exact hΦneg y hy) (fun y hy => by rw [hΦ]; exact hΦpos y hy)
    (fun y h0 hy => hE y (sub_eq_zero.mp h0) hy)
  -- `R(xΔ) = xΔ` and `Θ(xΔ) = xΔ`
  have hRΔ : ∀ y, R.act F.ρ (R.act F.ρ y - y) = R.act F.ρ y - y := fun y => by
    have := hΔΔ y; rw [sub_eq_zero] at this; exact this
  have hTΔ : ∀ y, R.act τ (R.act F.ρ y - y) = R.act F.ρ y - y := fun y => by
    have := hΔΦ y; rw [hΦ, hΔ, sub_eq_zero] at this; exact this
  refine ⟨?_, hRΔ x, ?_⟩
  · -- `m = ρ τ_m ρ`, so `ΔA = ΔRΘR = Δ`
    have hmρτρ : m = F.ρ * τ * F.ρ := by rw [hτ, hm]; s3_simp F
    rw [hmρτρ, R.act_mul, R.act_mul, hRΔ, hTΔ, hRΔ]
  · -- the image of `Δ` lies in `U⁺`: split `x = x⁺ + x⁻`
    have hsplit : x = -(x + R.act F.σ x) + (R.act F.σ x - x) := by
      linear_combination (norm := abel) h3 x
    have hSS : ∀ y, R.act F.σ (R.act F.σ y) = y := fun y => by
      rw [← R.act_mul, F.σ_sq, R.act_one]
    have hp : R.act F.σ (-(x + R.act F.σ x)) = -(x + R.act F.σ x) := by
      rw [map_neg, map_add, hSS]; abel
    have hn : R.act F.σ (R.act F.σ x - x) = -(R.act F.σ x - x) := by
      rw [map_sub, hSS]; abel
    have hΔ0 : ∀ z, R.act F.σ z = z → R.act F.ρ z - z = 0 := fun z hz =>
      hE _ (hRΔ z) (hΔpos z hz)
    have hxΔ : R.act F.ρ x - x = R.act F.ρ (R.act F.σ x - x) - (R.act F.σ x - x) := by
      have h0 := hΔ0 _ hp
      conv_lhs => rw [hsplit]
      rw [map_add]
      linear_combination (norm := abel) h0
    rw [hxΔ]; exact hΔneg _ hn

include hG h3 hpos hneg hE in
/-- **Lemma 4.2.**  If `U ≠ 0`, `E(U) = 0`, `G = [G,S]`, and both `U` and `U ⊗ k₋` are
admissible, then `U^G ≠ 0`. -/
theorem doublesign (hGS : G ≤ commS F G) (hU : ∃ x : U, x ≠ 0) :
    ∃ z : U, z ≠ 0 ∧ ∀ g ∈ G, R.act g z = z := by
  by_cases hΔ : ∃ x : U, R.act F.ρ x - x ≠ 0
  · -- `Δ ≠ 0`: the image of `Δ` is fixed by `ρ`, `σ` and every `m ∈ M(G)`
    obtain ⟨x, hx⟩ := hΔ
    refine ⟨R.act F.ρ x - x, hx, fun g hg => ?_⟩
    have hle : commS F G ≤ R.stab (R.act F.ρ x - x) :=
      commS_le F G hG _ (doublesign_core R F G hG h3 hpos hneg hE G.one_mem x).2.1
        (fun k hk => (doublesign_core R F G hG h3 hpos hneg hE hk x).1)
    exact hle (hGS hg)
  · -- `Δ = 0`: then `U⁻ = 0`, so `S` acts trivially and so does `[G,S] = G`
    simp only [not_exists, not_not] at hΔ
    have hρ : ∀ x, R.act F.ρ x = x := fun x => sub_eq_zero.mp (hΔ x)
    have hSS : ∀ y, R.act F.σ (R.act F.σ y) = y := fun y => by
      rw [← R.act_mul, F.σ_sq, R.act_one]
    have hσ : ∀ x, R.act F.σ x = x := fun x =>
      sub_eq_zero.mp (hE (R.act F.σ x - x) (hρ _) (by rw [map_sub, hSS]; abel))
    obtain ⟨x, hx⟩ := hU
    refine ⟨x, hx, fun g hg => ?_⟩
    have hle : commS F G ≤ R.stab x := commS_le F G hG _ (hρ x) (fun k _ => by
      change R.act (tr F.σ k) x = x
      simp only [tr, rc, F.σ_inv, R.act_mul, hσ, R.act_act_inv])
    exact hle (hGS hg)

end DoubleSign

end Doro
