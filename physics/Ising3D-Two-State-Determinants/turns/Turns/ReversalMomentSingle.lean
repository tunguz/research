import Turns.ReversalMomentSummable
import Turns.ReversalMomentResidueRepresentatives
import Turns.ReversalMomentFinish

/-! # The remaining evaluation on one active axis

Exactly one representative survives at the lower weight, and the next
weight consists of the same representative plus one two-axis projection.
The upper sum is finite. The lower sum is absolutely convergent by
Scale.first_summable for any centered marker, independently of the
implicit-root calculation.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles LastPole PowerSeries Finset IsUltrametricDist
open Cone (representative oneActive twoActive)

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

def PairFormula (K : Type) [Field K] [CharZero K] : Prop :=
  ∀ (p e g b : K) (k : ℕ),
    (∑ᶠ m, representative twoActive k (k+2)
      (coeff m (logOf (Cone.symbol 0 0 0 p e g b)))) = logCT p e b (2*g) (k+2)

omit [IsUltrametricDist K] in
theorem pair_finite (hp : PairFormula K) (p e g b : K) (k : ℕ) :
    ∑ m ∈ range (k+3), representative twoActive k (k+2)
      (coeff m (logOf (Cone.symbol 0 0 0 p e g b))) = logCT p e b (2*g) (k+2) := by
  rw [← hp, finsum_eq_sum_of_support_subset _ (s:=range (k+3))]
  intro m hm
  rw [Finset.mem_coe,mem_range]
  by_contra h
  apply hm
  let F := coeff m (logOf (Cone.symbol 0 0 0 p e g b))
  have hs : ∑ i ∈ F.coeff.support, AddMonoidAlgebra.single i (F.coeff i) = F :=
    AddMonoidAlgebra.sum_coeff_single F
  change representative twoActive k (k+2) F = 0
  rw [← hs,map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hd := Cone.even_support _ _ _ _ _ _ hi
  rw [Cone.representative_single,ite_eq_right (by omega)]

variable {x r j q p e g b : K} {h₃ : ‖(3:K)‖ < 1} {S : Scale p e b (2*g)}

/-- A scaled one-axis root at the primary and improved bounds.
The coefficient ring need not carry a norm. Bounds concern the
functionals after projecting to the base field. -/
structure SingleRoot {p e b γ : K} (S : Scale p e b γ) where
  R : Type
  [rRing : CommRing R]
  η : Root R
  L : R →+ K
  primary : ∃ μ, 0 ≤ μ ∧ μ < 1 ∧ Bound η L ‖S.χ‖ μ 1
  improved : residue S.P = 0 → residue S.E = 0 →
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Bound η L ‖S.χ‖ ε ε
  initial : ‖L η.a₀ + S.χ^2 * ((2*S.P+4*S.E : integers K) : K)‖ < ‖S.χ‖^2

attribute [instance] SingleRoot.rRing

structure SingleData (h₃ : ‖(3:K)‖ < 1) (x j q : K) (S : Scale p e b (2*g)) where
  a : SingleRoot S
  v : (integers K)⟦X⟧
  v_zero : constantCoeff v = 1
  U : ℕ → ℕ → integers K
  H : ℕ → (Inactive (ClosedResidue K) →+ ClosedResidue K)
  compat : ∀ u n, u ≤ 2 → residue (U u n) =
    H u ((rootA (residue S.P) (residue S.E) (PowerSeries.map residue v))^n)
  low : ∀ k : ℕ, ¬ 3 ∣ k →
    (∑' m, S.χ^(k+1) * representative oneActive k (k+1)
      (coeff m (logOf (Cone.symbol x j q (S.P:K) S.E (S.half h₃) S.B)))) =
        lower a.η a.L k
  high : ∀ k : ℕ, 2 ≤ k → ¬ 3 ∣ k →
    ∑ m ∈ range (k+3), representative oneActive k (k+2)
      (coeff m (logOf (Cone.symbol 0 0 0 (S.P:K) S.E (S.half h₃) S.B))) =
      upperCT (S.P:K) (S.E:K) (PowerSeries.map (integers K).subtype v)
        (fun u n => (U u n:K)) k

def OneAxis (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K]
    (h₃ : ‖(3:K)‖ < 1) : Prop :=
  ∀ (x j q p e g b : K), ‖x‖ < 1 → ‖j‖ < 1 → ‖q‖ < 1 →
    ∀ S : Scale p e b (2*g), Nonempty (SingleData h₃ x j q S)

namespace SingleData
theorem high_sum (d : SingleData h₃ x j q S) (hp : PairFormula K)
    (k : ℕ) (h : 2 ≤ k) (hk : ¬3 ∣ k) :
    S.secondSum h₃ k =
      upperCT (S.P:K) (S.E:K) (PowerSeries.map (integers K).subtype d.v)
        (fun u n => (d.U u n:K)) k + pairWeight S k := by
  rw [Scale.secondSum,← d.high k h hk,pairWeight,ite_eq_right (by omega : k ≠ 1)]
  have hpair := pair_finite hp (S.P:K) S.E (S.half h₃) S.B k
  rw [S.half_eq h₃] at hpair
  rw [← hpair,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => Cone.upper_rep _ _ _ _ _ _ _ _ _ (by omega)

variable [IsAlgClosed K] [CompleteSpace K]

theorem low_sum (d : SingleData h₃ (1-2*r) j q S) (M : Marker (Tensor.point r j q p e g b))
    (hc : Centered M) (k : ℕ) (hk : ¬3 ∣ k) :
    HasSum (S.firstRow h₃ (1-2*r) j q k) (lower d.a.η d.a.L k) := by
  have h := (S.first_summable h₃ M hc k hk).hasSum
  rw [← d.low k hk]
  convert h using 2
  funext m
  exact congrArg (S.χ^(k+1) * ·) (Cone.lower_rep (1-2*r) j q (S.P:K) S.E (S.half h₃) S.B m k (by omega)).symm

theorem remaining (d : SingleData h₃ (1-2*r) j q S)
    (hp : PairFormula K) (M : Marker (Tensor.point r j q p e g b)) (hc : Centered M)
    (hx : ‖1-2*r‖ < 1) (hj : ‖j‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    ∃ W : integers K, ¬3 ∣ k →
      (2 ≤ k → residue W =
        upper (residue S.P) (residue S.E) (PowerSeries.map residue d.v) d.H k) ∧
      HasSum (fun m => ((M.logData hc).f m).coeff (-(k:ℤ)))
        (lower d.a.η d.a.L k + S.χ^(k+2) * ((W:K) + pairWeight S k)) := by
  by_cases hk : 3 ∣ k
  · exact ⟨0,fun hn => (hn hk).elim⟩
  obtain ⟨δ,hδ,hs⟩ := S.split_sum h₃ M hc hx hj hq k hk (d.low_sum M hc k hk)
  by_cases h : 2 ≤ k
  · have := residue_char h₃
    obtain ⟨u,hu,hu'⟩ := upperCT_lift S.P S.E d.v d.U d.H d.compat k
    let y : integers K := ⟨δ,hδ.le⟩
    have hy : residue y = 0 := (valnorm_lt _).mpr hδ
    refine ⟨u + y,fun _ => ⟨fun _ => by rw [map_add,hy,add_zero,hu'],?_⟩⟩
    rw [d.high_sum hp k h hk,← hu,add_right_comm (u:K)] at hs
    exact hs
  · have h₁ : k = 1 := by omega
    have hn : ‖S.secondSum h₃ k + δ‖ ≤ 1 :=
      (norm_add_le_max _ _).trans (max_le (S.second_bound h₃ k hk) hδ.le)
    refine ⟨⟨_,hn⟩,fun _ => ⟨fun he => (h he).elim,?_⟩⟩
    rw [pairWeight,ite_eq_left h₁,add_zero]
    exact hs

theorem assemble (d : SingleData h₃ (1-2*r) j q S)
    (hp : PairFormula K) (M : Marker (Tensor.point r j q p e g b)) (hc : Centered M)
    (hx : ‖1-2*r‖ < 1) (hj : ‖j‖ < 1) (hq : ‖q‖ < 1) :
    Nonempty (Weights (M.logData hc) S) := by
  obtain ⟨μ,hμ,hμ',hb⟩ := d.a.primary
  choose W hW using d.remaining hp M hc hx hj hq
  refine ⟨⟨d.a.R,d.a.η,d.a.L,μ,hμ,hμ',hb,d.a.improved,d.a.initial,
    PowerSeries.map residue d.v,?_,d.H,W,fun k h hk => (hW k hk).1 h,
    fun k _ hk => (hW k hk).2⟩⟩
  rw [← coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
    coeff_zero_eq_constantCoeff_apply,d.v_zero,map_one]

end SingleData

theorem extract_both [CompleteSpace K] [IsAlgClosed K]
    (h₃ : ‖(3:K)‖ < 1) (h : OneAxis K h₃) (hp : PairFormula K) : Extraction K := by
  intro r j q p e g b hs S
  obtain ⟨M,hc⟩ := marker h₃ hs
  obtain ⟨hx,hj,hq,_⟩ := hs
  obtain ⟨d⟩ := h (1-2*r) j q p e g b hx hj hq S
  exact ⟨ℕ, M.logData hc, d.assemble hp M hc hx hj hq⟩

end Turns.ReversalMoment
