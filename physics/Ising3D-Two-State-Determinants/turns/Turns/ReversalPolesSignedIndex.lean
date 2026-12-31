import Turns.ReversalPolesDiagonal
import Turns.ReversalProjectionMomentsSigned

/-!
# The finite change of indices for the signed spatial moment

At perturbation order m = n+N, y counts powers of Y before the shift.
Its complementary degree d = m-y accounts for a factor a^d. To reach
a^N, the two powers still needed are j from the polynomial coefficient
and r from the signed moment. Thus j+r=y-n, exactly the old window
(N-r,r,j) of the sector calculation, including the two boundary cases.
-/
noncomputable section
namespace Turns.ReversalMixed.Universal
open Turns.Reversal.ProjectionMoments Pole Explicit PowerSeries Finset
open scoped Polynomial

namespace Signed

variable {K : Type*} [CommRing K]

abbrev Triplet := (_ : ℕ) × ℕ × ℕ

def residual (n y : ℕ) := if n ≤ y then antidiagonal (y-n) else ∅

theorem mem_residual (n y : ℕ) (a : ℕ × ℕ) :
    a ∈ residual n y ↔ y = n + a.2 + a.1 := by
  rw [residual]
  split
  · rw [HasAntidiagonal.mem_antidiagonal]; omega
  · simp only [notMem_empty, false_iff]; omega

theorem reindex (n N : ℕ) (f : ℕ → ℕ → ℕ → K) :
    ∑ y ∈ range (n+N+1), ∑ a ∈ residual n y, f y a.1 a.2 =
    ∑ i ∈ window N, f (n+move i) i.2 i.1.2 := by
  rw [← sum_sigma (range (n+N+1)) (residual n)
    (fun z : Triplet => f z.1 z.2.1 z.2.2)]
  refine sum_nbij' (fun z => ⟨(N-z.2.2,z.2.2),z.2.1⟩)
    (fun i => ⟨n+move i,i.2,i.1.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y,j,r⟩ hs
    simp only [mem_sigma,mem_range,mem_residual] at hs
    rw [index_iff]; dsimp; omega
  · rintro ⟨⟨ν,r⟩,j⟩ hs
    rw [index_iff] at hs
    simp only [mem_sigma,mem_range,mem_residual,move]; dsimp at hs; omega
  · rintro ⟨y,j,r⟩ hs
    rw [mem_sigma,mem_residual] at hs
    have h := hs.2
    dsimp at h
    simp only [move,← add_assoc,h]
  · rintro ⟨⟨ν,r⟩,j⟩ hs
    rw [index_iff] at hs
    dsimp at hs
    rw [show N-r = ν by omega]
  · rintro ⟨y,j,r⟩ hs
    rw [mem_sigma,mem_residual] at hs
    have h := hs.2
    dsimp at h
    simp only [move,← add_assoc,h]

def kernel (K : Type*) [CommRing K] (e : Exponents) : K⟦X⟧ :=
  let s := fun j => omegaSeries K j + 2 * xi K j
  s e.1 * s e.2.1 * s e.2.2

def addCT : Phases K[X] →+ K⟦X⟧ where
  toFun := signedCT
  map_zero' := by simp [signedCT]
  map_add' F G := by
    unfold signedCT
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intro; simp)
      (by intros; simp only [Polynomial.coe_add,add_mul])

theorem single (e : Exponents) (c : K[X]) :
    addCT (AddMonoidAlgebra.single e c) = (c : K⟦X⟧) * kernel K e := by
  change signedCT _ = _
  simp only [signedCT,kernel,AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [mul_assoc]

def component (F : Phases K[X][X]) (d j r : ℕ) :=
  ∑ e ∈ F.coeff.support, ((F.coeff e).coeff d).coeff j * coeff r (kernel K e)

theorem part_coeff (ρ : K) (n N y : ℕ) (F : Phases K[X][X]) (hy : y ≤ n+N) :
    coeff N (addCT (part ρ y (n+N-y) F)) =
      ∑ a ∈ residual n y, ρ^y * component F (n+N-y) a.1 a.2 := by
  simp only [part,Finsupp.sum,map_sum,single,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases h : n ≤ y
  · have h₁ : n+N-y ≤ N := by omega
    have h₂ : N-(n+N-y) = y-n := by omega
    simp only [ite_eq_left h₁,h₂,residual,ite_eq_left h,coeff_mul,Polynomial.coeff_coe,
      component,mul_sum]
    rw [sum_comm]
  · simp only [ite_eq_right (by omega : ¬ n+N-y ≤ N),mul_zero,sum_const_zero,
      residual,ite_eq_right h,sum_empty]

theorem diagonal_coeff (ρ : K) (n N : ℕ) (F : PowerSeries (Phases K[X][X])) :
    coeff N (signedCT (diagonal ρ (n+N) F)) =
      ∑ i ∈ window N, ρ^(n+move i) *
        component (coeff (n+move i) F) (i.1.1-i.2) i.2 i.1.2 := by
  change coeff N (addCT _) = _
  rw [diagonal,map_sum,map_sum]
  calc
    _ = ∑ y ∈ range (n+N+1), ∑ a ∈ residual n y,
        ρ^y * component (coeff y F) (n+N-y) a.1 a.2 :=
      sum_congr rfl fun y hy => part_coeff _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hy))
    _ = _ := by
      rw [reindex n N (fun y j r => ρ^y * component (coeff y F) (n+N-y) j r)]
      apply sum_congr rfl
      intro i hi
      rw [index_iff] at hi
      rw [show n+N-(n+move i) = i.1.1-i.2 by unfold move; omega]

end Signed
end Turns.ReversalMixed.Universal
