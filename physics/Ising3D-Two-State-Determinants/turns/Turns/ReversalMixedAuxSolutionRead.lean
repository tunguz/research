import Turns.ReversalMixedAuxSolutionTest

/-!
# From regular formal diagonals to actual common zeroes

The two observation maps are different linear combinations of the same
two inverse coefficients. The same formal curve and the same specialization
of the curve are used for both.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Reversal.Poles PowerSeries Projection.Mixed Decay Decay.PoleGroup
open Finset.HasAntidiagonal

variable {R : Type*} [CommRing R] {e b : R} {F H : ℕ × ℕ → R⟦X⟧}

theorem Diag.shift [IsDomain R] (h : Diag e b F) (he : e ≠ 0)
    (h₀ : ∀ j, F (0,j) = 0) :
    Diag e b (fun i => F (i.1+1,i.2)) := by
  intro n
  have hn := h (n+1)
  rw [Finset.sum_range_succ'] at hn
  simp only [Finset.Nat.antidiagonal_zero,Finset.sum_singleton,h₀,map_zero,mul_zero,add_zero] at hn
  apply mul_left_cancel₀ he
  rw [mul_zero,← hn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,Finset.mul_sum]
  simp only [h₀,map_zero,mul_zero,zero_add,Nat.add_sub_add_right]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  change e * (e^i * b^j * coeff (n-v) (F (i+1,j))) =
    e^(i+1) * b^j * coeff (n-v) (F (i+1,j))
  simp only [pow_succ',mul_assoc]

theorem Diag.neg (h : Diag e b F) :
    Diag e b (fun i => -F i) := by
  intro n
  simp only [map_neg,mul_neg,Finset.sum_neg_distrib,h n,neg_zero]

theorem Diag.combine (h : Diag e b F) (g : Diag e b H) (c : R) :
    Diag e b (fun i => F i - C c * H i) := by
  intro n
  have he (a u v : R) : a*(u-c*v) = a*u - c*(a*v) := by ring
  simp only [map_sub,coeff_C_mul,he,Finset.sum_sub_distrib,← Finset.mul_sum,
    h n,g n,mul_zero,sub_zero]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem axisU_zero (x z : integers K) (Y : (integers K)⟦X⟧) (t j : ℕ) :
    axisU x z Y (0,t) j = 0 := by
  have ht : coeffSeries (integers K).subtype 1 (0,t,0) = 0 := by
    apply PowerSeries.map_injective (red (integers K).subtype)
      (red_inj _ (integers K).subtype_injective)
    rw [coeffSeries_map,map_zero]
    exact eRow_zero _ _ _ _ _ _ _ (by decide) (Nat.zero_lt_succ 0)
  simp [axisU,ht,slice]

private theorem axis_poly (x z : integers K) (i : ℕ × ℕ) (k : ℕ) :
    ∃ p : Polynomial (integers K),
      (∀ y, p.eval y = coeff k ((Match.g₁ K).test
        (liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x) 1 (i.1,i.2,0)))) ∧
      ∀ (Y : (integers K)⟦X⟧) j,
        axisU x z Y i j ∈ (Match.g₁ K).split.ambient ∧
        coeff j (p.eval₂ C Y) = coeff k ((Match.g₁ K).test (axisU x z Y i j)) := by
  have h₁ : factor 1 ∈ (Match.g₁ K).pole :=
    factor_mem residue unit_lift _ (map_one _)
  have hl : Localized (factor 1) (coeffSeries (integers K).subtype 1 (i.1,i.2,0)) := by
    simpa [Reversal.ProjectionMoments.Pole.D,factor] using
      coeffSeries_local (integers K).subtype (integers K).subtype_injective 1
        (by decide) (i.1,i.2,0)
  obtain ⟨p,hp,hq⟩ := axis_test_poly _ h₁ hl x z k
  refine ⟨p,?_,hq⟩
  intro y
  have hs := coeffSeries_eval (integers K).subtype (integers K).subtype_injective
    (1+z) (2+y) (1+x) 1 (i.1,i.2,0)
  simp only [add_sub_cancel_left] at hs
  rw [hp,hs]

def AxisRegular (e b x z : integers K) (Y : (integers K)⟦X⟧) : Prop :=
  ∀ n, (∑ v ∈ Finset.range (n+1), ∑ i ∈ antidiagonal v,
    C (e^i.1*b^i.2) * axisU x z Y i (n-v)) ∈ (Match.g₁ K).split.right

private theorem axis_diag (e b x z : integers K) (he : e ≠ 0)
    (Y : (integers K)⟦X⟧) (h : AxisRegular e b x z Y) (k : ℕ) :
    ∃ p : ℕ × ℕ → Polynomial (integers K),
      (∀ i y, (p i).eval y = coeff k ((Match.g₁ K).test
        (liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x) 1 (i.1+1,i.2,0)))) ∧
      Diag e b (fun i => (p i).eval₂ C Y) := by
  let G := Match.g₁ K
  choose p hp hq using fun i => axis_poly x z i k
  have hz (j : ℕ) : (p (0,j)).eval₂ C Y = 0 := by
    ext1 n
    rw [(hq (0,j) Y n).2,axisU_zero,G.test_right G.split.right.zero_mem,map_zero,map_zero]
  have hd : Diag e b (fun i => (p i).eval₂ C Y) := by
    intro n
    have ha (v : ℕ) (i : ℕ × ℕ) := (hq i Y (n-v)).1
    have hb (v : ℕ) (i : ℕ × ℕ) : C (e^i.1*b^i.2) * axisU x z Y i (n-v) ∈ G.split.ambient :=
      axis_C_mem G (ha v i) _
    have ht := congrArg (coeff k) (G.test_right (h n))
    rw [G.test_sum (fun v _ => G.split.ambient.sum_mem (fun i _ => hb v i)),map_sum,map_zero] at ht
    rw [← ht]
    apply Finset.sum_congr rfl
    intro v _
    rw [G.test_sum (fun i _ => hb v i),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [test_axis_C G (ha v i),coeff_C_mul,(hq i Y (n-v)).2]
  exact ⟨fun i => p (i.1+1,i.2),fun i => hp _,hd.shift he hz⟩

theorem axisOfRegular [CompleteSpace K] (h₃ : ‖(3:K)‖ < 1)
    (χ e b x z : integers K) (hχ : residue χ = 0) (he : e ≠ 0)
    (Y : (integers K)⟦X⟧) (hY : constantCoeff Y = 0) (h : AxisRegular e b x z Y) :
    ∃ y : integers K, residue y = 0 ∧ AxisSolution (Match.readings K h₃) (χ*e) (χ*b) x y z := by
  obtain ⟨p,hp,dp⟩ := axis_diag e b x z he Y h 1
  obtain ⟨q,hq,dq⟩ := axis_diag e b x z he Y h 2
  obtain ⟨y,hy,hs⟩ := specializeAxis χ e b hχ Y hY
  refine ⟨y,hy,?_,?_⟩
  · refine hs x z _ (fun i => -p i) ?_ ?_
    · intro i w
      rw [Polynomial.eval_neg,hp]
      rfl
    · simp only [Polynomial.eval₂_neg]
      exact dp.neg
  · refine hs x z _ (fun i => p i - Polynomial.C (Match.half h₃) * q i) ?_ ?_
    · intro i w
      rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,hp,hq]
      rfl
    · simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C]
      exact dp.combine dq _

end Turns.ReversalMixed.Implicit
