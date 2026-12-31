import Turns.ReversalMixedMatch
import Turns.ReversalPolesLeading
import Turns.ReversalProjectionCombined

/-!
# Evaluating the mixed principal coefficients

The three parameter powers form one unconditional summation index. We
apply the uniform infinity test to the Taylor expansion of the projected
Euler derivative. This permits removing the first one or two vanishing
layers without fixing an order of summation.
-/

noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles Projection Decay.PoleGroup PowerSeries Filter Topology

section
variable {R K ι : Type*} [CommRing R] [Nontrivial R]
  [NormedField K] [IsUltrametricDist K]

theorem test_of_part (G : Decay.PoleGroup R) (φ : R →+* K)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) {w : ι → R} {z : ι → PowerSeries R}
    (hw : Tendsto (φ ∘ w) cofinite (𝓝 0)) (hz : ∀ i, z i ∈ G.split.ambient)
    (hs : ∀ n, HasSum (fun i => φ (w i) * φ (coeff n (G.split.part (z i)))) 0)
    (j : ℕ) : HasSum (fun i => φ (w i) * φ (coeff j (G.test (z i)))) 0 := by
  let a (i : ι) := C (w i) * G.split.part (z i)
  have hl (i) := (G.split.part_mem (hz i)).1
  have ha (i) : a i ∈ G.split.ambient := G.split.lmem (G.test_scale (hl i) _).1
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (coeff n (a i))‖ < ε := by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hw ε he] with i hi
    intro n
    rw [dist_zero_right] at hi
    dsimp only [a]
    rw [coeff_C_mul,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφ _)).trans_lt hi
  have hs' (n : ℕ) : HasSum (fun i => φ (coeff n (a i))) 0 := by
    simpa only [a,coeff_C_mul,map_mul] using hs n
  refine (G.ultra_test_zero φ hφ (L := fun _ => 0) ha hu hs' tendsto_const_nhds j).congr_fun
    fun i => ?_
  have ht : G.test (G.split.part (z i)) = G.test (z i) := by
    apply G.test_unique (G.split.lmem (hl i))
    rw [Test,G.part_left (hl i)]
    exact G.test_spec (hz i)
  dsimp only [a]
  rw [(G.test_scale (hl i) _).2,ht,coeff_C_mul,map_mul]

end

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem shift {E r l : integers K} (hE : E ≠ 0) (m : ℕ)
    {f : Multi → integers K} (hz : ∀ i, i.1 < m → f i = 0)
    (hs : HasSum (fun i =>
       (integers K).subtype (Implicit.weight E r l i) * (integers K).subtype (f i)) 0) :
    HasSum (fun i : Multi => (integers K).subtype
       (Implicit.weight E r l i * f (i.1+m,i.2))) 0 := by
  let g : Multi → Multi := fun i => (i.1+m,i.2)
  have hg : Function.Injective g := fun i j e => by
    have h := congrArg Prod.snd e
    have h1 := congrArg Prod.fst e
    exact Prod.ext (Nat.add_right_cancel h1) h
  have hs' := (hg.hasSum_iff (f := fun i =>
    (integers K).subtype (Implicit.weight E r l i) * (integers K).subtype (f i)) (by
      intro i hi
      have ht : i.1 < m := by
        by_contra! h
        exact hi ⟨(i.1-m,i.2),Prod.ext (Nat.sub_add_cancel h) rfl⟩
      rw [hz i ht,map_zero,mul_zero])).mpr hs
  have hn : (integers K).subtype E ^ m ≠ 0 := pow_ne_zero m
    (fun e => hE (Subtype.ext e))
  have h := hs'.mul_left (((integers K).subtype E ^ m)⁻¹)
  rw [mul_zero] at h
  refine h.congr_fun fun i => ?_
  dsimp only [Function.comp,g,Implicit.weight]
  simp only [pow_add,map_mul,map_pow]
  field_simp

end Turns.ReversalMixed.Match
