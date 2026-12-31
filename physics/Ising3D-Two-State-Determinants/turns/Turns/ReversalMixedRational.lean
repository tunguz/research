import Turns.ReversalMixedCoeff
import Turns.ReversalMixedMatch
import Turns.ReversalMixedRationalLocal

/-!
# Sampling the mixed principal measurements

On every finite set of samples in the residue disk, we interpolate
the simple and double coefficients at the fixed pole and the simple
coefficient at the moving pole simultaneously and exactly.
-/
noncomputable section
namespace Turns.ReversalMixed.Match

open Reversal.Poles Implicit Reversal.ProjectionMoments.Pole Projection.Mixed
open Decay Decay.PoleGroup Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

private theorem eval_series (x y z : integers K) (m : ℕ) (j : Projection.Mixed.Degree) :
    PowerSeries.map (subst x y z) (coeffSeries (integers K).subtype m j) =
      liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x) m j := by
  simpa only [add_sub_cancel_left] using
    coeffSeries_eval (integers K).subtype (integers K).subtype_injective (1+z) (2+y) (1+x) m j

private theorem fixed_samples {s : Set (Triple (integers K))} (hs : s.Finite)
    (j : Projection.Mixed.Degree) (n : ℕ) :
    ∃ p : Tri (integers K), ∀ x y z, (x,y,z) ∈ s → subst x y z p =
      PowerSeries.coeff n ((g₁ K).test (liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x) 1 j)) := by
  have hf : Localized (PoleGroup.factor (1:Tri (integers K)) * PoleGroup.factor 0)
      (coeffSeries (integers K).subtype 1 j) := by
    simpa [D,PoleGroup.factor] using coeffSeries_local (integers K).subtype
      (integers K).subtype_injective 1 (by decide) j
  obtain ⟨p,hp⟩ := Interp.interpolate residue unit_lift
    (one_ne_zero : (1:ClosedResidue K) ≠ 0) hs (by simp) (by simp) hf n
  exact ⟨p,fun x y z h => by simpa only [g₁,eval_series] using hp x y z h⟩

theorem first_approximable (h₃ : ‖(3:K)‖ < 1) (I : Ideal (integers K)) (i : Triple ℕ) :
    Approximable residue I ((readings K h₃).first i) := by
  intro s hs _
  obtain ⟨p,hp⟩ := fixed_samples hs (i.1+1,i.2.2,i.2.1) 1
  refine ⟨-p,?_⟩
  intro x y z h
  rw [map_neg,hp x y z h]
  simp only [readings,l₁,sub_self]; exact I.zero_mem

theorem second_approximable (h₃ : ‖(3:K)‖ < 1) (I : Ideal (integers K)) (i : Triple ℕ) :
    Approximable residue I ((readings K h₃).second i) := by
  intro s hs _
  obtain ⟨p,hp⟩ := fixed_samples hs (i.1+1,i.2.2,i.2.1) 1
  obtain ⟨q,hq⟩ := fixed_samples hs (i.1+1,i.2.2,i.2.1) 2
  refine ⟨p-const (half h₃)*q,?_⟩
  intro x y z h
  rw [map_sub,map_mul,subst_const,hp x y z h,hq x y z h]
  simp only [readings,l₂,sub_self]; exact I.zero_mem

private theorem moving_local (j : Projection.Mixed.Degree) :
    Localized (PoleGroup.factor (1+(1+C (C X)):Tri (integers K)) *
      PoleGroup.factor (1-(1+C (C X)))) (coeffSeries (integers K).subtype 2 j) := by
  rw [mul_comm]
  simpa [D] using coeffSeries_local (integers K).subtype
    (integers K).subtype_injective 2 (by decide) j

theorem moving_approximable (h₃ : ‖(3:K)‖ < 1) (I : Ideal (integers K)) (i : Triple ℕ) :
    Approximable residue I ((readings K h₃).moving i) := by
  intro s hs h
  let j : Projection.Mixed.Degree := (i.1+2,i.2.2,i.2.1)
  have h₂ : (2:ClosedResidue K) ≠ 0 := by
    let _ := residue_char h₃
    exact (show ((2:ℕ) : ClosedResidue K) ≠ 0 by
      rw [Ne,CharP.cast_eq_zero_iff]
      decide)
  have he (x y z : integers K) (hx : (x,y,z) ∈ s) : 1+residue (1+z) = 2 := by
    rw [map_add,(h x y z hx).2.2,map_one,add_zero,one_add_one_eq_two]
  have ha (x y z : integers K) (hx : (x,y,z) ∈ s) :
      residue (subst x y z (1+(1+C (C X)))) = 2 := by
    rw [map_add,map_one,map_add,map_one]
    simpa [subst] using he x y z hx
  have hb (x y z : integers K) (hx : (x,y,z) ∈ s) :
      residue (subst x y z (1-(1+C (C X)))) ≠ 2 := by
    simp [subst,(h x y z hx).2.2,h₂.symm]
  obtain ⟨p,hp⟩ := Interp.interpolate residue unit_lift h₂ hs ha hb (moving_local j) 1
  refine ⟨4*(1+(1+C (C X)))*p,?_⟩
  intro x y z hx
  have hne : 1+residue (1+z) ≠ 0 := (he x y z hx).trans_ne h₂
  have hg : g₂ (1+z) hne = ofResidue residue unit_lift h₂ := by
    simp only [g₂,he x y z hx]
  rw [map_mul,hp x y z hx,eval_series,
    show subst x y z (4*(1+(1+C (C X)))) = 4*(1+(1+z)) by simp [subst]]
  simp only [readings,dite_eq_left hne,d,hg,j,sub_self]
  exact I.zero_mem

end Turns.ReversalMixed.Match
