import Ising.Shared.Criticality.PlusStates.Pressure

/-! # Spatial means of plus states under translation

The centred cube of radius `M` translates to the box of side `2 * M + 1`.
Translation preserves the magnetization at each corresponding site, so any
limit over growing boxes also holds for the centred cubes.
-/

open Ising3D Filter Topology
open Finset hiding box

namespace Magnetization

/-- Average of the one-site spin expectations with plus boundary and field `h`. -/
noncomputable def plusSpatialMean (K h : ℝ) (Λ : Finset Site) : ℝ :=
  (∑ x ∈ Λ, plusMagM K h Λ x) / (Λ.card : ℝ)

/-- Moving a region and all its spins by the same lattice vector preserves their mean. -/
theorem plusSpatialMean_translate (K h : ℝ) (Λ : Finset Site) (a : Site) :
    plusSpatialMean K h (Λ.image (· + a)) = plusSpatialMean K h Λ := by
  unfold plusSpatialMean
  rw [card_image_of_injective _ (add_left_injective a),
    sum_image (add_left_injective a).injOn]
  exact congrArg (· / (Λ.card : ℝ))
    (sum_congr rfl fun x _ ↦ plusMag_field_translate K h Λ a x)

/-- Transfer a limit along boxes with all sides growing to the centred cubes. -/
theorem tendsto_plusSpatialMean_cube_of_box {K h m : ℝ}
    (ht : Tendsto (fun L ↦ plusSpatialMean K h (box L)) atTop (𝓝 m)) :
    Tendsto (fun M ↦ plusSpatialMean K h (cube M)) atTop (𝓝 m) := by
  have hdiag : Tendsto (fun M : ℕ ↦ (fun _ ↦ 2 * M + 1 : Fin 3 → ℕ)) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun L ↦ ⟨univ.sup L, fun M hM i ↦ ?_⟩
    have hi : L i ≤ M := (le_sup (f := L) (mem_univ i)).trans hM
    change L i ≤ 2 * M + 1
    omega
  refine (ht.comp hdiag).congr fun M ↦ ?_
  let a : Site := fun _ ↦ M
  have heq : box (fun _ ↦ 2 * M + 1) = (cube M).image (· + a) := by
    ext x
    simp only [box, cube, Fintype.mem_piFinset, mem_Ico, mem_image, mem_Icc]
    constructor
    · intro hx
      refine ⟨x - a, fun i ↦ ?_, sub_add_cancel x a⟩
      have := hx i
      simp only [Pi.sub_apply, a]
      omega
    · rintro ⟨y, hy, rfl⟩ i
      have := hy i
      simp only [Pi.add_apply, a]
      omega
  simpa only [Function.comp_apply, heq] using plusSpatialMean_translate K h (cube M) a

end Magnetization
