import Turns.ReversalProjectionMomentsExtract
import Turns.ReversalDecayRing

/-!
# Integrality of the graded determinant

The determinant uses only additions, subtractions, products and the six
signed phase monomials. We first record the subring criterion for an
arbitrary phase evaluation, then apply it to the graded input.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula

variable {R U : Type*} [CommRing R] [CommRing U]

/-- The polynomial determinant evaluated in any target subring. -/
theorem value_mem (S : Subring R) (T : Subring U) (d : Input R)
    (ψ : Phases R →+* U) {y t : U}
    (hy : y ∈ T) (ht : t ∈ T)
    (hc : ∀ x ∈ S, ψ (const x) ∈ T)
    (hv : ∀ i, ψ (V i) ∈ T) (hw : ∀ i, ψ (W i) ∈ T)
    (ha : d.a₀ ∈ S) (hm : d.M ∈ S) (hb : d.B ∈ S) (hr : d.ρ ∈ S)
    (hl : d.ℓ ∈ S) (hp : d.p ∈ S) (he : d.E ∈ S) (hq : d.q ∈ S) :
    value d ψ y t ∈ T := by
  have h₂ : (2 : R) ∈ S := by rw [← one_add_one_eq_two]; exact S.add_mem S.one_mem S.one_mem
  have hu (i : Fin 3) : ψ (d.w i) ∈ T := by
    rw [Input.w, map_sub]
    exact T.sub_mem (hc _ (S.add_mem S.one_mem ha)) (hv i)
  have hs (i : Fin 3) : ψ (d.S i) ∈ T := by
    rw [Input.S, map_mul, map_pow, map_sub]
    exact T.mul_mem (T.pow_mem (T.sub_mem (hu i) (hc _ h₂)) _) (hw i)
  have hj (i j : Fin 3) : ψ (d.pair i j) ∈ T := by
    rw [Input.pair, map_mul, map_pow, map_sub, map_mul]
    exact T.mul_mem (T.pow_mem (T.sub_mem (hu i) (hu j)) _) (T.mul_mem (hw i) (hw j))
  have hL (i : Fin 3) : L d ψ y i ∈ T := by
    rw [L, map_sub, map_mul]
    exact T.add_mem T.one_mem (T.mul_mem hy (T.sub_mem
      (hc _ (S.mul_mem hr (S.pow_mem hm _))) (T.mul_mem (hc _ hm) (hu i))))
  have hH (i : Fin 3) : H d ψ y t i ∈ T := by
    rw [H, map_sub, map_mul]
    exact T.add_mem (hL i) (T.mul_mem hy (T.mul_mem (T.sub_mem
      (T.mul_mem (hc _ (S.add_mem hp (S.mul_mem (S.mul_mem h₂ hr) he))) (hs i))
      (hc _ (S.mul_mem h₂ hp))) ht))
  have hF (i : Fin 3) : F d ψ y t i ∈ T := by
    rw [F, map_add, map_mul, map_sub, map_mul]
    exact T.add_mem (T.add_mem (hL i)
      (T.mul_mem hy (T.add_mem (T.mul_mem (hc _ hb) (hu i)) (hc _ hl))))
      (T.mul_mem hy (T.mul_mem (T.sub_mem
        (T.mul_mem (hc _ (S.add_mem (S.add_mem hp hq) (S.mul_mem hr he))) (hs i))
        (hc _ (S.add_mem (S.mul_mem h₂ hp) (S.mul_mem h₂ hq)))) ht))
  have hd (i j : Fin 3) : pairTerm d ψ y t i j ∈ T := by
    rw [pairTerm, map_mul]
    exact T.mul_mem (T.pow_mem hy _) (T.mul_mem (T.mul_mem
      (hc _ (S.mul_mem he (S.pow_mem (S.sub_mem S.one_mem ha) _))) (hj i j)) ht)
  have hδ (i j k : Fin 3) : delta d ψ y t i j k ∈ T :=
    T.sub_mem (T.mul_mem (T.mul_mem (T.sub_mem (hH i) (hF i)) (hF j)) (hF k))
      (T.mul_mem (hd i j) (hF k))
  exact T.add_mem (T.add_mem (T.add_mem (T.mul_mem (T.mul_mem (hF 0) (hF 1)) (hF 2))
    (hδ 0 1 2)) (hδ 1 2 0)) (hδ 2 0 1)

private theorem integral_C {S : Subring R} {x : R} (h : x ∈ S) : C x ∈ psRing S := by
  apply mem_psRing.mpr
  intro n
  rw [coeff_C]
  split
  · exact h
  · exact S.zero_mem

private theorem integral_X (S : Subring R) : X ∈ psRing S := by
  apply mem_psRing.mpr
  intro n
  rw [coeff_X]
  split
  · exact S.one_mem
  · exact S.zero_mem

theorem integral_phase {S : Subring R} {x : R⟦X⟧} (h : x ∈ psRing S) (e : Exponents) :
    φ R (AddMonoidAlgebra.single e x) ∈ psRing (psRing (phRing S)) := by
  apply integral_C
  apply mem_psRing.mpr
  intro n
  apply mem_phRing.mpr
  intro v
  rw [coeff_lift, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact mem_psRing.mp h n
  · rw [map_zero]
    exact S.zero_mem

/-- Every coefficient of the original determinant, including all four
series markers and the three Laurent exponents, remains in S. -/
theorem graded_integral (S : Subring R) {M B ρ ℓ p E q : R}
    (hM : M ∈ S) (hB : B ∈ S) (hρ : ρ ∈ S) (hℓ : ℓ ∈ S)
    (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S) :
    graded (Explicit.family M B ρ ℓ p E q) ∈
      psRing (psRing (phRing (psRing (psRing S)))) := by
  let A := psRing (psRing S)
  let T := psRing A
  have hv {x : R} (h : x ∈ S) : Explicit.val x ∈ T :=
    integral_C (integral_C (integral_C h))
  refine value_mem T _ (Explicit.family M B ρ ℓ p E q) (φ (Explicit.A R))
    (integral_X _) (integral_C (integral_X _)) ?_ ?_ ?_
    (T.mul_mem (integral_C (integral_C (integral_X _))) (integral_X A))
    (hv hM) (hv hB) (T.mul_mem (hv hρ) (integral_X A))
    (T.mul_mem (hv hℓ) (integral_X A)) (hv hp) (hv hE) (hv hq)
  · exact fun _ hx ↦ integral_phase hx 0
  · exact fun _ ↦ integral_phase T.one_mem _
  · exact fun _ ↦ integral_phase T.one_mem _

end Turns.Reversal.ProjectionMoments.Pole
