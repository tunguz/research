import Turns.ReversalStraightFluxSymbols

/-! # The exact normalization after imposing the inverse identities -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
namespace Flux
open Tensor MvPolynomial

variable {K R : Type*} [CommRing K] [CommRing R]

private theorem ratios (m : ℕ) (φ : Free K →+* R) (hy : φ (C (C (Y K)*X 6)) = 1) :
    Ratios (state φ (hand K m)) (φ (C (C (Y K)))) := by
  simp only [map_mul] at hy
  constructor <;>
    simp only [state,hand,data,map_mul,map_sub,map_ofNat]
  · rw [mul_comm,hy]
  · rw [mul_assoc,mul_comm _ (φ (C (C (Y K)))),hy,mul_one]
  · ring
  · ring
  · ring
  · ring

private theorem geom_eq (t v r z : R) (hr : (1-t)*r = 1) (hz : (1-r*v)*z = 1) :
    (1-t-v)*(r*z) = 1 := by
  rw [← mul_assoc,sub_mul,hr,mul_comm v,hz]

private theorem valid (m : ℕ) (φ : Free K →+* R) (hy : φ (C (C (Y K)*X 6)) = 1)
    (hv : ∀ j : Fin 3, j.val < m → φ (C (X (vi j) * X (zi j))) = 1)
    (hφ : ∀ j, (1 - φ (C (formula K m j))) * φ (X j) = 1)
    (hr : φ (C ((1 - X 6) * ratio K)) = 1) (j : Fin 3) :
    Valid (state φ (hand K m)) (site φ (freeAxis K m j)) (φ (C (C (Y K))))
      (φ (C (factorAt K m j))) := by
  have ht := ratios m φ hy
  have hg := hφ j
  by_cases ha : j.val < m
  · have hz := hv j ha
    simp only [formula,ha,↓reduceIte,map_mul,map_sub,map_one] at hz hr hg
    refine Valid.of_active (v := φ (C (X (vi j)))) ht ?_ ?_ ?_ ?_ ?_
    · simp only [site,freeAxis,ha,↓reduceIte]
    · simp only [site,freeAxis,ha,↓reduceIte,state,hand,map_sub,map_add,map_one]
    · simp only [factorAt,ha,↓reduceIte,map_sub,map_add,map_mul,map_one]
    · simpa only [site,freeAxis,ha,↓reduceIte] using hz
    · simp only [site,freeAxis,ha,↓reduceIte,state,hand,data,map_mul]
      exact geom_eq _ _ _ _ hr hg
  · simp only [formula,ha,↓reduceIte,map_mul,map_sub,data] at hg
    refine Valid.of_passive ht ?_ ?_ ?_ ?_
    · simp only [site,freeAxis,ha,↓reduceIte]
    · simp only [site,freeAxis,ha,↓reduceIte,state,hand,data,map_mul]
    · simp only [factorAt,ha,↓reduceIte,map_one]
    · simp only [site,freeAxis,ha,↓reduceIte,state,hand,data,map_mul]
      linear_combination hg

theorem down_eq (m : ℕ) (φ : Free K →+* R) (hy : φ (C (C (Y K)*X 6)) = 1)
    (hv : ∀ j : Fin 3, j.val < m → φ (C (X (vi j) * X (zi j))) = 1)
    (hφ : ∀ j, (1 - φ (C (formula K m j))) * φ (X j) = 1)
    (hr : φ (C ((1 - X 6) * ratio K)) = 1) :
    φ (left K m) = φ (right K m) := by
  simp only [left,right,ground,map_mul]
  rw [map_adjusted φ (hand K m) (freeAxis K m),map_raw φ (hand K m) (freeAxis K m)]
  exact normalize (a := fun j => site φ (freeAxis K m j)) (g := fun j => φ (C (factorAt K m j)))
    (ratios m φ hy) (valid m φ hy hv hφ hr)

end Flux

end Turns.Reversal.Straight.Infinity.Jet
