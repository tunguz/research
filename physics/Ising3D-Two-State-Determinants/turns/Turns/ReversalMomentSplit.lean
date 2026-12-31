import Turns.ReversalMomentIsolate
import Turns.ReversalMomentTail
import Turns.ReversalMomentAxisSingle
import Turns.ReversalMomentWeights
import Turns.ReversalMomentExactTraceSupport

/-!
# Per-degree error estimate for the third pole

χ is the active scale. It need not have the same valuation as the
total-degree marker used to establish convergence of the row series.
-/
noncomputable section
namespace Turns.ReversalMoment
open LastPole Reversal.Poles IsUltrametricDist Filter

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {r j q p e g b : K}

/-- The third-pole chart records g = γ/2. -/
def Scale.half (S : Scale p e b (2*g)) (h₃ : ‖(3:K)‖ < 1) : integers K :=
  ⟨(S.G:K)/2, show ‖(S.G:K)/2‖ ≤ 1 by
    rw [norm_div,Leading.norm_two h₃,div_one]
    exact S.G.property⟩

variable (S : Scale p e b (2*g)) (h₃ : ‖(3:K)‖ < 1)

theorem Scale.half_eq : 2 * (S.half h₃ : K) = (S.G:K) :=
  mul_div_cancel₀ _ (by norm_num)

theorem Scale.half_mul : S.χ^2 * (S.half h₃ : K) = g := by
  rw [show (S.half h₃:K) = (S.G:K)/2 by rfl,← mul_div_assoc, ← S.hγ]
  field_simp

def Scale.firstRow (x j q : K) (k m : ℕ) : K :=
  S.χ^(k+1) * (Cone.row x j q (S.P:K) S.E (S.half h₃) S.B m k).coeff (k+1)

def Scale.nextRow (k m : ℕ) : K :=
  (Cone.row 0 0 0 (S.P:K) S.E (S.half h₃) S.B m k).coeff (k+2)

theorem Scale.next_zero (k m : ℕ) (hm : k+2 < m) : S.nextRow h₃ k m = 0 := by
  rw [nextRow,Cone.row,Cone.weightPoly,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := Cone.even_support _ _ _ _ _ _ hi
  rw [Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right (by omega)]

variable [IsAlgClosed K]

theorem Scale.split {x : K} (hx : ‖x‖ < 1) (hj : ‖j‖ < 1) (hq : ‖q‖ < 1)
    (m k : ℕ) (hk : ¬3 ∣ k) :
    ‖(Cone.raw x j q p e g b m).coeff (-(k:ℤ)) -
      (S.firstRow h₃ x j q k m + S.χ^(k+2) * S.nextRow h₃ k m)‖ < ‖S.χ‖^(k+2) := by
  have hk₀ : 0 < k := by omega
  let X : integers K := ⟨x,hx.le⟩
  let J : integers K := ⟨j,hj.le⟩
  let Q : integers K := ⟨q,hq.le⟩
  have H := two_weights (Cone.row x j q (S.P:K) S.E (S.half h₃) S.B m k) k
    (fun n hn => Cone.row_low _ _ _ _ _ _ _ _ _ _ hk₀ hn)
    (Cone.row_integral h₃ X J Q S.P S.E (S.half h₃) S.B m k hk)
    S.pos S.small (Cone.row_diff h₃ X J Q S.P S.E (S.half h₃) S.B m k hk hx hj hq (k+2))
  rw [Cone.eval_row _ _ _ _ _ _ _ _ _ _ (norm_pos_iff.mp S.pos),
    ← S.hp,← S.he, S.half_mul h₃, ← S.hb] at H
  exact H

theorem Scale.next_bound (k m : ℕ) (hk : ¬3 ∣ k) : ‖S.nextRow h₃ k m‖ ≤ 1 := by
  exact Cone.row_integral h₃ 0 0 0 S.P S.E (S.half h₃) S.B m k hk (k+2)

def Scale.secondSum (k : ℕ) : K := ∑ m ∈ Finset.range (k+3), S.nextRow h₃ k m

omit [IsAlgClosed K] in
theorem Scale.next_hasSum (k : ℕ) : HasSum (S.nextRow h₃ k) (S.secondSum h₃ k) := by
  apply hasSum_sum_of_ne_finset_zero
  intro m hm
  exact S.next_zero h₃ k m (by simp at hm; omega)

theorem Scale.second_bound (k : ℕ) (hk : ¬ 3 ∣ k) : ‖S.secondSum h₃ k‖ ≤ 1 := by
  have h (s : Finset ℕ) : ‖∑ i ∈ s, S.nextRow h₃ k i‖ ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (norm_add_le_max _ _).trans (max_le (S.next_bound h₃ k a hk) ih)
  exact h _

variable [CompleteSpace K]

theorem Scale.split_sum (M : Marker (Tensor.point r j q p e g b)) (hc : Centered M)
    (hx : ‖1-2*r‖ < 1) (hj : ‖j‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) (hk : ¬3 ∣ k)
    {y : K} (hl : HasSum (S.firstRow h₃ (1-2*r) j q k) y) :
    ∃ d : K, ‖d‖ < 1 ∧ HasSum (fun m => ((M.logData hc).f m).coeff (-(k:ℤ)))
      (y + S.χ^(k+2) * (S.secondSum h₃ k + d)) := by
  let f := fun m => ((M.logData hc).f m).coeff (-(k:ℤ))
  have hf : Summable f := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) M.small) fun m => by
      dsimp only [f]
      rw [M.raw_log hc]
      exact M.raw_bound hc h₃ m k hk
  let c := S.χ^(k+2)
  let d := ∑' m, f m
  have hsum : HasSum f d := hf.hasSum
  have hp : 0 < ‖c‖ := by dsimp only [c]; rw [norm_pow]; exact pow_pos S.pos _
  have hlt : ‖d - (y + c * S.secondSum h₃ k)‖ < ‖c‖ := by
    apply Leading.norm_sum_lt hp (hsum.sub (hl.add ((S.next_hasSum h₃ k).mul_left c)))
    intro m
    dsimp only [f,c]
    rw [M.raw_log hc,norm_pow]
    exact S.split h₃ hx hj hq m k hk
  refine ⟨(d - (y + c*S.secondSum h₃ k))/c,?_,?_⟩
  · rwa [norm_div,div_lt_one hp]
  change HasSum f (y + c * (S.secondSum h₃ k + _))
  rwa [mul_add,mul_div_cancel₀ _ (norm_pos_iff.mp hp),← add_assoc,add_sub_cancel]

end Turns.ReversalMoment
