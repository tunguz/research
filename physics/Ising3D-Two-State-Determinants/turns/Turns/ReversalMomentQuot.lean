import Turns.ReversalMomentSupport

/-!
# The complete normalized determinant satisfies the support bound

Divide on each axis before multiplying. All appearances of D⁻¹ are
paired with w², wτ, or τ². In the pair term both diagonal monomials
are treated separately, which is needed when exactly one axis is active.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries LastPole.Tensor

variable {R : Type*} [CommRing R]

theorem cone_w₂ (i : Fin 3) : ConeSeries ((w : S R)^2 * invD i) := by
  rw [sq,w,invD,v_mul,v_mul]
  apply cone_v
  fin_cases i <;> decide

theorem cone_wτ (i : Fin 3) : ConeSeries ((w : S R)*τ*invD i) := by
  rw [w,τ,invD,v_mul,v_mul]
  apply cone_v
  fin_cases i <;> decide

theorem cone_τ₂ (i : Fin 3) : ConeSeries ((τ : S R)^2 * invD i) := by
  rw [sq,τ,invD,v_mul,v_mul]
  apply cone_v
  fin_cases i <;> decide

theorem cone_two : ConeSeries (2 : S R) := by
  rw [show (2:S R) = 1+1 by ring]
  exact cone_one.add cone_one

theorem cone_four : ConeSeries (4 : S R) := by
  rw [show (4:S R) = 2*2 by ring]
  exact cone_two.mul cone_two

theorem cone_eight : ConeSeries (8 : S R) := by
  rw [show (8:S R) = 4*2 by ring]
  exact cone_four.mul cone_two

theorem cone_dx (x : R) (i : Fin 3) : ConeSeries (Dx (scalar x) τ (D i)) := by
  have hx := cone_scalar x
  have h := cone_one.sub hx
  exact ((h.pow 2).add ((hx.mul h).mul cone_τ)).add (hx.mul (cone_D _))

theorem cone_Wn (i : Fin 3) : ConeSeries (Wn τ (D i) * invD i : S R) := by
  rw [show Wn τ (D i) * invD i = τ^2*invD i - 2*(2-τ) + (D i : S R) by
    unfold Wn
    linear_combination (D i - 2*(2-τ)) * (invD_D (R:=R) i)]
  exact ((cone_τ₂ i).sub (cone_two.mul (cone_two.sub cone_τ))).add (cone_D i)

theorem cone_Hn (x j p e : R) (i : Fin 3) :
    ConeSeries (Hn (scalar x) (scalar j) (w^2*scalar p) (w^2*scalar e) τ (D i) *
      invD i) := by
  let h := Dx (scalar x) τ (D i)
  let y : S R := 1 - τ
  have hh : ConeSeries h := cone_dx x i
  have hw := cone_Wn (R:=R) i
  unfold Hn
  convert (show ConeSeries
      (h + (w^2*invD i) * (2*scalar p+8*scalar e) * y * (h + 2*scalar j*y) +
        (w^2*scalar p+2*(w^2*scalar e)) * (Wn τ (D i) * invD i) +
        scalar j*(τ^2*invD i+D i-2)) by
      have hP := cone_scalar p
      have hE := cone_scalar e
      have hJ := cone_scalar j
      have hy : ConeSeries y := cone_one.sub cone_τ
      exact ((hh.add ((((cone_w₂ i).mul ((cone_two.mul hP).add (cone_eight.mul hE))).mul
        hy).mul (hh.add ((cone_two.mul hJ).mul hy)))).add
        ((((cone_w.pow 2).mul hP).add (cone_two.mul ((cone_w.pow 2).mul hE))).mul hw)).add
        (hJ.mul (((cone_τ₂ i).add (cone_D i)).sub cone_two))) using 1
  dsimp only [h,y]
  linear_combination (Dx (scalar x) τ (D i) + scalar j*(D i-2)) * (invD_D (R:=R) i)

theorem cone_Un (x j q e g b : R) (i : Fin 3) :
    ConeSeries (Un (scalar x) (scalar j) (scalar q) (w^2*scalar e)
      (2*(w^2*scalar g)) (w*scalar b) τ (D i) * invD i) := by
  let h := Dx (scalar x) τ (D i)
  have hh : ConeSeries h := cone_dx x i
  have hw := cone_Wn (R:=R) i
  unfold Un
  convert (show ConeSeries
      ((w^2*invD i*(2*scalar g)*(1-τ) + (w*τ*invD i-w)*scalar b) *
         (h + 2*scalar j*(1-τ)) + (scalar q-w^2*scalar e)*(Wn τ (D i) * invD i))
      by
      have hy : ConeSeries (1-τ : S R) := cone_one.sub cone_τ
      exact ((((cone_w₂ i).mul (cone_two.mul (cone_scalar g))).mul hy).add
          (((cone_wτ i).sub cone_w).mul (cone_scalar b)) |>.mul
        (hh.add ((cone_two.mul (cone_scalar j)).mul hy))).add
        (((cone_scalar q).sub ((cone_w.pow 2).mul (cone_scalar e))).mul hw)) using 1
  dsimp only [h]
  linear_combination
    -(w*scalar b*(Dx (scalar x) τ (D i) + 2*scalar j*(1-τ))) * (invD_D (R:=R) i)

theorem cone_pair (i j : Fin 3) :
    ConeSeries ((w:S R)^2 * (D i-D j)^2 * invD i * invD j) := by
  have h : (w:S R)^2 * (D i-D j)^2 * invD i * invD j =
      D i*(w^2*invD j) + D j*(w^2*invD i) - 2*w^2 := by
    linear_combination
      (w^2 * (D i*invD j - 2*D j*invD j)) * (invD_D (R:=R) i) +
      (w^2 * (D j*invD i - 2)) * (invD_D (R:=R) j)
  rw [h]
  exact (((cone_D i).mul (cone_w₂ j)).add ((cone_D j).mul (cone_w₂ i))).sub
    (cone_two.mul (cone_w.pow 2))

theorem cone_delta (x j : R) : ConeSeries (Δ (scalar x) (scalar j) τ) := by
  have hx := (cone_scalar x).pow 2
  have hj := cone_scalar j
  have h : ConeSeries (1-τ : S R) := cone_one.sub cone_τ
  exact (cone_one.add (((cone_four.mul hj).sub (cone_two.mul hx)).mul h)).add
    (((hx.add (cone_two.mul hj)).pow 2).mul (h.pow 2))

theorem cone_core {h u : Fin 3 → S R} (hh : ∀ i, ConeSeries (h i))
    (hu : ∀ i, ConeSeries (u i)) : ConeSeries (core h u) :=
  (((((hh 0).mul (hh 1)).mul (hh 2)).sub
    (((((hh 0).mul (hu 1)).mul (hu 2)).add (((hh 1).mul (hu 2)).mul (hu 0))).add
      (((hh 2).mul (hu 0)).mul (hu 1)))).sub
    (((cone_two.mul (hu 0)).mul (hu 1)).mul (hu 2)))

theorem cone_numerator {h u : Fin 3 → S R} {δ e : S R}
    (hh : ∀ i, ConeSeries (h i * invD i)) (hu : ∀ i, ConeSeries (u i * invD i))
    (he : ConeSeries e) (hδ : ConeSeries δ) :
    ConeSeries (invD 0*invD 1*invD 2 * numerator h u D (w^2*e) δ) := by
  let H := fun i => h i * invD i
  let U := fun i => u i * invD i
  let pair := fun i j k => w^2*(D i-D j)^2 * invD i * invD j * (H k + U k)
  have hp (i j k) : ConeSeries (pair i j k) :=
    (cone_pair i j).mul ((hh k).add (hu k))
  have hc : ConeSeries (core H U) := cone_core hh hu
  have hfinal := hc.sub ((he.mul hδ).mul (((hp 0 1 2).add (hp 1 2 0)).add (hp 2 0 1)))
  convert hfinal using 1
  unfold numerator core
  dsimp only [pair,H,U]
  ring

theorem cone_symbol (x j q p e g b : R) : ConeSeries (symbol x j q p e g b) :=
  cone_numerator (cone_Hn x j p e) (cone_Un x j q e g b)
    (cone_scalar e) (cone_delta x j)

theorem log_support [Algebra ℚ R] (x j q p e g b : R) (n : ℕ) :
    Good (coeff n (logOf (symbol x j q p e g b))) :=
  ((cone_symbol _ _ _ _ _ _ _).log (symbol_const _ _ _ _ _ _ _)) n

end Turns.ReversalMoment.Cone
