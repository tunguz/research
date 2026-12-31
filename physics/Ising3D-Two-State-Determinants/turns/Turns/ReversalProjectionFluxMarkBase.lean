import Turns.ReversalStraightMarkEval

/-!
# Evaluation of a finite marked tensor without nilpotence

Only the inactive relation `w = T W` enters the two inactive entries.
Consequently the finite geometric sums can remain unevaluated, even
when the image of the radial variable is not nilpotent.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux.MarkTensor
open Tensor

variable {R : Type*} [CommRing R]

/-- The projected chart leaves the unused active coordinate W at zero. -/
def clean (i : Site R) : Site R := { i with W := if i.active then 0 else i.W }

theorem clean_H (s : State R) (i : Site R) : H s i = H s (clean i) := by
  cases h : i.active <;> simp [H,clean,phase,excess,h]

theorem clean_U (s : State R) (i : Site R) : U s i = U s (clean i) := by
  cases h : i.active <;> simp [U,clean,phase,excess,h]

theorem clean_cross (s : State R) (i j : Site R) :
    cross s i j = cross s (clean i) (clean j) := by
  cases hi : i.active <;> cases hj : j.active <;> simp [cross,clean,hi,hj]

section Rest
variable {s : State R} {x t D e V : R} {i : Site R}
    (h : Second s x t D e V) (hw : i.w = s.T*i.W)
include h hw

theorem rest_excess : excess s i = s.ρ * Second.K x t i := by
  rw [excess,hw,h.T,Second.K]
  linear_combination 4*s.ρ*i.z*h.inv

theorem rest_H (ha : i.active = false) :
    H s i = Second.L x i + D*x + s.ρ*(s.p+2*s.ρ*s.E)*Second.K x t i := by
  simp only [H,ha,Bool.false_eq_true,↓reduceIte,h.r,h.d,h.e',rest_excess h hw,h.E,Second.L]
  ring

theorem rest_U (ha : i.active = false) :
    U s i = s.B*(1-x-Second.L x i) + V*x + s.ρ*(s.q-s.ρ*s.E)*Second.K x t i := by
  simp only [U,ha,Bool.false_eq_true,↓reduceIte,h.c,h.e',rest_excess h hw,h.E,Second.L]
  ring
end Rest

section Eval
open Mark Mark.Data
variable {A : Type*} [CommRing A] (d : Data A) (N : ℕ) (φ : Rep A →+* R)

theorem chart (hinv : φ (C d.x) * φ (C d.t) = 1) :
    Second (d.evalState φ) (φ (C d.x)) (φ (C d.t)) (φ (param 0)) (φ (param 1))
      (φ (param 2)) := by
  refine ⟨hinv,?_,?_,rfl,?_,?_,?_,?_⟩ <;>
    simp only [evalState,state,map_mul,map_sub,map_add,map_pow,map_ofNat]

theorem rest (i : Fin 3) (hi : d.active i = false) :
    (d.evalSite N φ i).w = (d.evalState φ).T * (d.evalSite N φ i).W := by
  simp [evalSite,site,evalState,hi]

variable (hinv : φ (C d.x) * φ (C d.t) = 1) (hτ : φ tau = 1-φ (C d.x))
include hinv hτ

theorem hTerm_eq (i : Fin 3) :
    φ (d.hTerm N i) = H (d.evalState φ) (clean (d.evalSite N φ i))*φ (d.normal N i) := by
  rw [hTerm,map_mul,← clean_H]
  congr 1
  cases hi : d.active i
  · have ha : (d.evalSite N φ i).active = false := hi
    rw [ite_eq_right Bool.false_ne_true,rest_H (chart d φ hinv) (rest d N φ i hi) ha,d.eval_L]
    simp only [map_mul,map_add,map_ofNat,d.eval_K N φ i hτ]
    rfl
  · rw [ite_eq_left rfl,d.eval_H]

theorem uTerm_eq (i : Fin 3) :
    φ (d.uTerm N i) = U (d.evalState φ) (clean (d.evalSite N φ i))*φ (d.normal N i) := by
  rw [uTerm,map_mul,← clean_U]
  congr 1
  cases hi : d.active i
  · have ha : (d.evalSite N φ i).active = false := hi
    rw [ite_eq_right Bool.false_ne_true,rest_U (chart d φ hinv) (rest d N φ i hi) ha,d.eval_L]
    simp only [map_mul,map_add,map_sub,hτ,d.eval_K N φ i hτ]
    rfl
  · rw [ite_eq_left rfl,d.eval_U]

theorem determinant_eq :
    let s := d.evalState φ
    let b := fun j => clean (d.evalSite N φ j)
    let a := fun j => φ (d.normal N j)
    φ (d.determinant N) = tri (H s (b 0)*a 0) (H s (b 1)*a 1) (H s (b 2)*a 2)
      (U s (b 0)*a 0) (U s (b 1)*a 1) (U s (b 2)*a 2)
      (cross s (b 0) (b 1)*a 0*a 1) (cross s (b 1) (b 2)*a 1*a 2)
      (cross s (b 2) (b 0)*a 2*a 0) := by
  have pair (i j : Fin 3) : φ (d.pairTerm N i j) =
      cross (d.evalState φ) (clean (d.evalSite N φ i)) (clean (d.evalSite N φ j)) *
        φ (d.normal N i) * φ (d.normal N j) := by
    rw [pairTerm,map_mul,map_mul,d.eval_cross,clean_cross]
  simp only [determinant,tri,map_mul,map_add,map_sub,map_ofNat,
    hTerm_eq d N φ hinv hτ,uTerm_eq d N φ hinv hτ,pair]

end Eval
end Turns.Reversal.Straight.Flux.MarkTensor
