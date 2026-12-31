import Turns.ReversalProjectionDivide
import Turns.ReversalDecayEuler

/-!
# Dividing out the first nonzero parameter scale

At the isolated reciprocal residues cancellation by an integer is performed
in the field. At the common residue we retain the divided derivative, which
is integral in every parameter coefficient even for a highly ramified scale.
-/

noncomputable section
namespace Turns.Projection
open Filter Topology IsUltrametricDist
open scoped PowerSeries Polynomial
open Polynomial Turns.Decay Turns.Decay.PoleGroup

variable {R k K ι : Type*} [CommRing R] [Nontrivial R] [Field k]
    [NormedField K] [IsUltrametricDist K]

private theorem strict_sum {x : ι → K} {r : ℝ} (hr : 0 < r)
    (s : Finset ι) (hx : ∀ i ∈ s, ‖x i‖ < r) : ‖∑ i ∈ s, x i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hx i (Finset.mem_insert_self _ _))
      (ih fun j hj => hx _ (Finset.mem_insert_of_mem hj)))

/-- A possibly infinite set of smaller terms cannot mask one strict leading
coefficient. In particular no uniform strict gap below the leading norm
is required. -/
theorem leading_small {w x : ι → K} {a : ι}
    (ha : w a ≠ 0) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ∀ i, i ≠ a → ‖w a‖ ≤ ‖w i‖ → x i = 0)
    (hs : HasSum (fun i => w i * x i) 0) : ‖x a‖ < 1 := by
  classical
  have hp := norm_pos_iff.mpr ha
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, w i * x i) atTop (𝓝 0) := hs
  obtain ⟨s,hs,hs'⟩ := ((Metric.tendsto_nhds.mp ht _ hp).and
    (eventually_ge_atTop ({a} : Finset ι))).exists
  rw [dist_zero_right] at hs
  have h : ‖∑ i ∈ s.erase a, w i * x i‖ < ‖w a‖ := by
    apply strict_sum hp
    intro i hi
    by_cases h : ‖w a‖ ≤ ‖w i‖
    · rw [hu i (Finset.mem_erase.mp hi).1 h,mul_zero,norm_zero]
      exact hp
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans_lt (lt_of_not_ge h)
  rw [← norm_neg] at h
  have he := (norm_add_le_max _ _).trans_lt (max_lt hs h)
  rw [← sub_eq_add_neg, Finset.sum_erase_eq_sub
    (hs' (Finset.mem_singleton_self a)), sub_sub_cancel, norm_mul] at he
  by_contra! hn
  exact (not_le_of_gt he) (le_mul_of_one_le_right hp.le hn)

variable (φ : R →+* K) (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)

def component {ξ : k} (hξ : ξ ≠ 0) (n : ℕ) (z : R⟦X⟧) : K :=
  φ (PowerSeries.coeff n ((ofResidue ρ hρ hξ).split.part z))

/-- Each term is one monomial in the parameters. The index may retain a
multidegree or gather terms of equal degree in any subset of the parameters. -/
structure SectorSeries (M B : R) (ι : Type*) where
  j₀ : ι → R⟦X⟧
  j₁ : ι → R⟦X⟧
  j₂ : ι → R⟦X⟧
  j₃ : ι → R⟦X⟧
  z : ι → R⟦X⟧
  w : ι → K
  sector : ∀ i, Sector M B (j₀ i) (j₁ i) (j₂ i) (j₃ i)
  divided : ∀ i, -6*z i = total (j₀ i) (j₁ i) (j₂ i) (j₃ i)
  ambient : ∀ {ξ : k} (hξ : ξ ≠ 0) i, z i ∈ (ofResidue ρ hρ hξ).split.ambient
  vanishes : ∀ {ξ : k} (hξ : ξ ≠ 0) n, HasSum (fun i => w i *
    component φ ρ hρ hξ n (z i)) 0

namespace SectorSeries
variable {φ ρ hρ} {M B : R} {ξ : k}
  (D : SectorSeries φ ρ hρ M B ι)
  (hφ : ∀ x, ‖φ x‖ ≤ 1) (hr : ∀ x, ‖φ x‖ < 1 → ρ x = 0)

include hφ hr

theorem leading (hξ : ξ ≠ 0) {a : ι} (ha : D.w a ≠ 0)
    {j : ι → R⟦X⟧} {d : K} (hd : ‖d‖ = 1)
    (hj : j a ∈ (ofResidue ρ hρ hξ).split.ambient)
    (hu : ∀ i, i ≠ a → ‖D.w a‖ ≤ ‖D.w i‖ → j i = 0)
    (he : ∀ i, ‖D.w a‖ ≤ ‖D.w i‖ → ∀ n,
      component φ ρ hρ hξ n (D.z i) = d * component φ ρ hρ hξ n (j i)) :
    RegularAt ξ⁻¹ (PowerSeries.map ρ (j a)) := by
  apply regularAt_of_projection ρ hρ hξ hj
  ext n
  rw [PowerSeries.coeff_map,map_zero]
  apply hr
  have hm (i) (hi : i ≠ a) (h : ‖D.w a‖ ≤ ‖D.w i‖) :
      component φ ρ hρ hξ n (D.z i) = 0 := by
    rw [he i h,hu i hi h,component,part_away _ (AddSubgroup.zero_mem _),
      map_zero,map_zero,mul_zero]
  have hs := leading_small (x := fun i => component φ ρ hρ hξ n (D.z i))
    ha (fun _ => hφ _) hm (D.vanishes hξ n)
  rw [he a le_rfl,norm_mul,hd,one_mul] at hs
  exact hs

omit hφ hr [Nontrivial R] [IsUltrametricDist K] in
private theorem move {f g : R⟦X⟧} (n : ℕ) {a b : ℕ}
    (h : -(a : R⟦X⟧)*f = (b : R⟦X⟧)*g) :
    -(a : K)*φ (PowerSeries.coeff n f) = (b : K)*φ (PowerSeries.coeff n g) := by
  have e := congrArg (fun z => φ (PowerSeries.coeff n z)) h
  simpa only [neg_mul,map_neg,PowerSeries.coeff_natCast_mul,map_mul,map_natCast] using e

variable [CharZero K] [CharP k 3]
omit hφ hr [IsUltrametricDist K] in
theorem first_eq (hb : ρ B ≠ 0) (hm : ρ M ≠ 0) (i : ι) (n : ℕ) :
    component φ ρ hρ hm n (D.z i) = -1 * component φ ρ hρ hm n (D.j₁ i) := by
  let G := ofResidue ρ hρ hm
  have he : -6*G.split.part (D.z i) = 6*G.split.part (D.j₁ i) := by
    rw [← part_neg_six G (D.ambient hm i),D.divided]
    exact (D.sector i).isolate_first ρ hρ hb hm
  have ht := move (φ := φ) (a := 6) (b := 6) n (by simpa using he :
    -((6:ℕ):R⟦X⟧)*G.split.part (D.z i) = ((6:ℕ):R⟦X⟧)*G.split.part (D.j₁ i))
  simp only [Nat.cast_ofNat,G] at ht
  unfold component
  linear_combination -ht / 6

omit hφ hr [IsUltrametricDist K] in
theorem second_eq (hb : ρ B ≠ 0) (hm : ρ M + ρ B ≠ 0) (i : ι) (n : ℕ) :
    component φ ρ hρ hm n (D.z i) = -2 * component φ ρ hρ hm n (D.j₂ i) := by
  let G := ofResidue ρ hρ hm
  have he : -6*G.split.part (D.z i) = 12*G.split.part (D.j₂ i) := by
    rw [← part_neg_six G (D.ambient hm i),D.divided]
    exact (D.sector i).isolate_second ρ hρ hb hm
  have ht := move (φ := φ) (a := 6) (b := 12) n (by simpa using he :
    -((6:ℕ):R⟦X⟧)*G.split.part (D.z i) = ((12:ℕ):R⟦X⟧)*G.split.part (D.j₂ i))
  simp only [Nat.cast_ofNat,G] at ht
  unfold component
  linear_combination -ht / 6

omit hφ hr [IsUltrametricDist K] [CharP k 3] in
theorem common_eq (hb : ρ B ≠ 0) (hm : ρ M - ρ B ≠ 0) (i : ι) (h₃ : D.j₃ i = 0) (n : ℕ) :
    component φ ρ hρ hm n (D.z i) = -2 * component φ ρ hρ hm n (D.j₂ i) := by
  let G := ofResidue ρ hρ hm
  have he : -6*G.split.part (D.z i) = 12*G.split.part (D.j₂ i) := by
    rw [← part_neg_six G (D.ambient hm i),D.divided]
    rw [(D.sector i).isolate_common ρ hρ hb hm,h₃,part_away _ (AddSubgroup.zero_mem _),
      mul_zero,add_zero]
  have ht := move (φ := φ) (a := 6) (b := 12) n (by simpa using he :
    -((6:ℕ):R⟦X⟧)*G.split.part (D.z i) = ((12:ℕ):R⟦X⟧)*G.split.part (D.j₂ i))
  simp only [Nat.cast_ofNat,G] at ht
  unfold component
  linear_combination -ht / 6

omit [CharZero K] [IsUltrametricDist K] [Nontrivial R] in
private theorem norm_neg_two : ‖(-2 : K)‖ = 1 := by
  rw [norm_neg,← map_ofNat φ 2]
  refine le_antisymm (hφ _) ?_
  by_contra! hn
  have he := hr _ hn
  rw [map_ofNat] at he
  exact two_ne he

/-- Scale out η and η² respectively. The common residue isolates the second
sector only on the terms of size at least ‖η²‖. Nothing about division by
three in the smaller terms is assumed beyond integrality of z itself. -/
theorem initial (hB : ρ B ≠ 0) {a b : ι}
    (ha : D.w a ≠ 0) (hb : D.w b ≠ 0)
    (h₁ : ∀ i, i ≠ a → ‖D.w a‖ ≤ ‖D.w i‖ → D.j₁ i = 0)
    (h₂ : ∀ i, i ≠ b → ‖D.w b‖ ≤ ‖D.w i‖ → D.j₂ i = 0)
    (h₃ : ∀ i, ‖D.w b‖ ≤ ‖D.w i‖ → D.j₃ i = 0)
    {P E Q : k} {f g : k⟦X⟧}
    (hf : f * ↑(factor (ρ M)) =
      (↑(-(X*C P - C (2*E)*X^2) : k[X]) : k⟦X⟧))
    (hg : g * ↑((factor (ρ M - ρ B)*factor (ρ M + ρ B))^2 : k[X]) =
      (↑(-X^2 * numerator (ρ M) (ρ B) P E Q ^2 : k[X]) : k⟦X⟧))
    (hef : PowerSeries.map ρ (D.j₁ a) = PowerSeries.X * d⁄dX f)
    (heg : PowerSeries.map ρ (D.j₂ b) = PowerSeries.X * d⁄dX g) :
    Initial (ρ M) (ρ B) P E Q := by
  refine ⟨⟨f,hf,?_⟩,⟨g,hg,?_,?_⟩⟩
  · intro hm
    rw [← hef]
    exact D.leading hφ hr hm ha (d := -1) (by simp)
      ((D.sector a).ambient ρ hρ hm).1 h₁ (fun i _ => D.first_eq hB hm i)
  · intro hp
    rw [← heg]
    exact D.leading hφ hr hp hb (d := -2) (norm_neg_two hφ hr)
      ((D.sector b).ambient ρ hρ hp).2.1 h₂ (fun i _ => D.second_eq hB hp i)
  · intro hm
    rw [← heg]
    exact D.leading hφ hr hm hb (d := -2) (norm_neg_two hφ hr)
      ((D.sector b).ambient ρ hρ hm).2.1 h₂ (fun i hi => D.common_eq hB hm i (h₃ i hi))

end SectorSeries
end Turns.Projection
