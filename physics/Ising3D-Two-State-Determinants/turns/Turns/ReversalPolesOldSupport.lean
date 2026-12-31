import Turns.ReversalPolesOldValid
import Turns.ReversalStraightGrowthRows
import Turns.ReversalStraightGrowthDetFaceMap
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Active and passive phase support in every logarithm window

Projecting forbidden variables to zero fixes the geometric inverses,
the adjusted determinant, and therefore the entire finite logarithm.
This works before taking coefficients, uniformly in the size of the window.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity.Jet MvPolynomial
open scoped LaurentPolynomial

namespace Screen

def allowed (m : ℕ) (i : Fin 16) : Prop :=
  ∀ j : Fin 3, if j.val < m then i ≠ wi j else i ≠ vi j ∧ i ≠ zi j

variable {K : Type*} [CommRing K]

def variableAt (K : Type*) [CommRing K] (m : ℕ) (i : Fin 16) : Infinity.Jet.Ring K :=
  open Classical in if allowed m i then X i else 0

def project (K : Type*) [CommRing K] (m : ℕ) : Infinity.Jet.Ring K →+* Infinity.Jet.Ring K :=
  (aeval (variableAt K m)).toRingHom

theorem keep {m : ℕ} {i : Fin 16} (h : allowed m i) :
    project K m (X i) = X i := by
  change aeval (variableAt K m) (X i) = _
  rw [aeval_X,variableAt,ite_eq_left h]

theorem early (m : ℕ) (i : Fin 16) (hi : i.val < 7) :
    project K m (X i) = X i := by
  apply keep
  intro j
  split <;> simp only [wi,vi,zi,ne_eq,Fin.ext_iff] <;> omega

theorem scalar (m : ℕ) (a : K[T;T⁻¹]) : project K m (C a) = C a := by
  change aeval (variableAt K m) (C a) = _
  rw [aeval_C]
  rfl

theorem data_fixed (m : ℕ) : Adjust.mapState (project K m) (data K) = data K := by
  simp only [Adjust.mapState,data,map_mul,map_sub,map_ofNat,scalar,
    early m 0 (by decide),early m 1 (by decide),early m 2 (by decide),
    early m 3 (by decide),early m 4 (by decide),early m 5 (by decide),
    early m 6 (by decide)]

theorem site_fixed (m N : ℕ) (j : Fin 3) :
    Adjust.mapSite (project K m) (axis K m N j) = axis K m N j := by
  unfold axis
  split
  · rename_i hj
    have hv : allowed m (vi j) := by
      intro i
      split <;> simp only [wi,vi,zi,ne_eq,Fin.ext_iff] <;> omega
    have hz : allowed m (zi j) := by
      intro i
      split <;> simp only [wi,vi,zi,ne_eq,Fin.ext_iff] <;> omega
    simp only [Adjust.mapSite,data,ratio,geom,map_add,map_one,map_sub,map_mul,map_neg,
      map_zero,map_pow,map_sum,scalar,early m 5 (by decide),early m 6 (by decide),keep hv,keep hz]
  · rename_i hj
    have hw : allowed m (wi j) := by
      intro i
      split <;> simp only [wi,vi,zi,ne_eq,Fin.ext_iff] <;> omega
    simp only [Adjust.mapSite,data,geom,map_sub,map_mul,map_zero,map_pow,map_sum,
      early m 5 (by decide),early m 6 (by decide),keep hw]

theorem adjusted_fixed (m N : ℕ) : project K m (adjusted K m N) = adjusted K m N := by
  simp only [adjusted,Adjust.map_det,data_fixed,site_fixed]

theorem log_fixed [Algebra ℚ K] (m N : ℕ) :
    project K m (logarithm K m N) = logarithm K m N := by
  simp only [logarithm,map_sum,map_mul,map_pow,map_sub,map_one,scalar,adjusted_fixed]

theorem vars [Nontrivial K] {m : ℕ} {f : Infinity.Jet.Ring K}
    (h : project K m f = f) {i : Fin 16} (hi : i ∈ f.vars) : allowed m i := by
  rw [← h] at hi
  obtain ⟨j,_,hj⟩ := mem_vars_aeval (variableAt K m) f hi
  rw [variableAt] at hj
  split at hj
  · rename_i ha
    rw [vars_X,Finset.mem_singleton] at hj
    exact hj.symm ▸ ha
  · simp at hj

theorem valid [Nontrivial K] {m : ℕ} {f : Infinity.Jet.Ring K}
    (h : project K m f = f) {u : Index} (hu : u ∈ f.coeff.support) : Valid m u := by
  have hh (i : Fin 16) (hi : u i ≠ 0) : allowed m i :=
    vars h ((mem_vars_iff_mem_support i).mpr ⟨u,hu,Finsupp.mem_support_iff.mpr hi⟩)
  intro j
  split
  · rename_i hj
    by_contra hn
    have hw := hh (wi j) hn j
    rw [ite_eq_left hj] at hw
    exact hw rfl
  · rename_i hj
    constructor
    · by_contra hn
      have hv := hh (vi j) hn j
      rw [ite_eq_right hj] at hv
      exact hv.1 rfl
    · by_contra hn
      have hz := hh (zi j) hn j
      rw [ite_eq_right hj] at hz
      exact hz.2 rfl

end Screen

theorem valid_log {K : Type*} [CommRing K] [Algebra ℚ K] [Nontrivial K]
    (m N : ℕ) {u : Index} (hu : u ∈ (logarithm K m N).coeff.support) : Valid m u :=
  Screen.valid (Screen.log_fixed m N) hu

end Turns.Reversal.Straight.Flux
