import Turns.ReversalPolesSpatialSupport
import Turns.ReversalPolesBridgeMarkMono
import Turns.ReversalPolesSpatialMono

/-! # Reduction of the marked trace to Laurent monomials

Expand each of the two finite supports independently. Restrict the
comparison of elementary terms to the support allowed by the original
determinant, so the active and passive axes never overlap.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset ProjectionMoments Mark.Projection
open scoped LaurentPolynomial

theorem single_over_sum {R M I : Type*} [Semiring R] (u : M) (s : Finset I) (f : I → R) :
    AddMonoidAlgebra.single u (∑ i ∈ s, f i) =
      ∑ i ∈ s, AddMonoidAlgebra.single u (f i) :=
  map_sum (AddMonoidAlgebra.singleAddHom u) f s

variable {K : Type*} [Field K]

theorem mark_laurent_read (m n N : ℕ) (b : Exp) (hn : b 5 < N)
    (u : Mark.Deg) (e : Exponents) (hu : AxisRead m u (axes K m u)) (he : passive m e)
    (p : K[T;T⁻¹]) :
    ct m b n (markEval K m (AddMonoidAlgebra.single u (AddMonoidAlgebra.single e p))) =
      ∑ r ∈ range N, if (bump r).1 + u.1 = b then Mark.Projection.read n (ray K u)
        (multiplier K m r e * p) else 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T z a =>
    rw [markEval_mono]
    exact mono_ct hu he z a n N b hn
  | add f g hf hg =>
    rw [AddMonoidAlgebra.single_add,AddMonoidAlgebra.single_add,map_add,map_add,hf,hg,
      ←sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split <;> simp [mul_add]

theorem mark_sector_read (m n N t : ℕ) (b : Exp) (hn : b 5 < N)
    (h : ∀ (u : Mark.Deg), (∀ j : Fin 3, j.val < m → u.2.2 j = 0) →
      AxisRead m u (axes K m u)) :
    ct m b n (marked K m N t) =
      ∑ r ∈ range N, ∑ u ∈ (raw K m N t).coeff.support,
        if (bump r).1 + u.1 = b then
          ∑ e ∈ ((raw K m N t).coeff u).coeff.support, Mark.Projection.read n (ray K u)
            (multiplier K m r e * ((raw K m N t).coeff u).coeff e) else 0 := by
  rw [marked,sum_comm]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (raw K m N t)]
  rw [Finsupp.sum,map_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single ((raw K m N t).coeff u)]
  rw [Finsupp.sum,single_over_sum,map_sum,map_sum]
  let F := raw K m N t
  have ht (e : Exponents) (he : e ∈ (F.coeff u).coeff.support) := by
    obtain ⟨hu,hp⟩ := raw_support m N t u e (K:=K) (Finsupp.mem_support_iff.mp he)
    exact mark_laurent_read m n N b hn u e (h u hu) hp ((F.coeff u).coeff e)
  rw [sum_congr rfl ht,sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp [sum_ite_irrel,F]

end Turns.Reversal.Straight.Flux
