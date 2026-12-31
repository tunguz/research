import Turns.ReversalPolesSpatialInactiveEmbed

/-! # Product coefficients of inactive axes

The ordinary step variable is shared. In a fixed split of its degree,
each spatial Laurent index selects one coefficient on just one axis.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries RepeatDegree
open ProjectionMoments (Exponents Phases)
open AddMonoidAlgebra (mapDomainRingHom)
variable (K : Type*) [CommRing K]

private theorem laurent_product (f g h : LaurentPolynomial K) (e : Exponents) :
    (mapDomainRingHom K (axisHom 0) f * mapDomainRingHom K (axisHom 1) g *
      mapDomainRingHom K (axisHom 2) h).coeff e =
      f.coeff e.1 * g.coeff e.2.1 * h.coeff e.2.2 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f k hf hk => simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hk]
  | single i a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g k hg hk => simp only [map_add, mul_add, add_mul, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hg, hk]
    | single j b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add h k hh hk => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, hh, hk]
      | single k c =>
        rcases e with ⟨a', b', c'⟩
        simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          show axisHom 0 i = (i,0,0) from rfl, show axisHom 1 j = (0,j,0) from rfl,
          show axisHom 2 k = (0,0,k) from rfl, Prod.mk_add_mk, add_zero, zero_add, Prod.ext_iff]
        by_cases hi : i = a' <;> by_cases hj : j = b' <;> by_cases hk : k = c' <;>
          simp [hi, hj, hk]

theorem product_coeff (f g h : AxisSeries K) (n : ℕ) (e : Exponents) :
    (coeff n (embed K 0 f * embed K 1 g * embed K 2 h)).coeff e =
      coeff n (project e.1 f * project e.2.1 g * project e.2.2 h) := by
  simp only [embed, project, coeff_mul, coeff_map, coeff_mk, Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, laurent_product]

end Turns.Reversal.Straight.Flux
