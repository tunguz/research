import Turns.ReversalStraightSubstituteZero
import Turns.ReversalStraightResonanceFrozen
import Turns.ReversalStraightMarkWindow

/-!
# Removing the finite active factors on the frozen face

Each normalized ray costs at most one inverse phase and a tensor term
costs at most three. In the j-th power this gives a joint bound of 3j,
uniform in the other marked degrees. Any omitted Vᵢ^t shifts an active
exponent back to a nonnegative value, where the full kernel vanishes.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset Window
open scoped LaurentPolynomial

section Base
variable {K : Type*} [CommRing K]

def activeFrozen (K : Type*) [CommRing K] (k : ℕ) : Rep (Coeff K) :=
  Frozen.frozen (ProjectionMoments.const (LaurentPolynomial.T 1))
    (if 0 < k then some (ProjectionMoments.W 0) else none)
    (if 1 < k then some (ProjectionMoments.W 1) else none)
    (if 2 < k then some (ProjectionMoments.W 2) else none)

def activeFactor (K : Type*) [CommRing K] (k t : ℕ) : Rep (Coeff K) :=
  ∏ i : Fin 3, if i.val < k then C (1 - ProjectionMoments.V i ^ t) else 1

private theorem pole_low (i : Fin 3) (p : Option (Coeff K)) :
    Low 0 (Frozen.pole i p) := by
  cases p
  · exact (Close.basic (k:=0) (t:=0) _).left
  · exact low_zero

private theorem jump_low (i : Fin 3) (k : ℕ) :
    Low 1 (C (Frozen.shift (if i.val < k then some (ProjectionMoments.W i) else none)) :
      Rep (Coeff K)) := by
  split
  · apply Low.C
    simp only [Frozen.shift,sub_eq_add_neg]
    exact (ProjectionMoments.wc i).add (ProjectionMoments.bounded_one.neg.mono (by decide))
  · exact Low.C ProjectionMoments.bounded_zero

private theorem core_low {D e V B q τ x r₀ r₁ r₂ z₀ z₁ z₂ : Rep (Coeff K)}
    (hD : Low 0 D) (he : Low 0 e) (hV : Low 0 V) (hB : Low 0 B)
    (hq : Low 0 q) (hτ : Low 0 τ) (hx : Low 0 x)
    (ha : Low 0 r₀) (hb : Low 0 r₁) (hc : Low 0 r₂)
    (hi : Low 1 z₀) (hj : Low 1 z₁) (hk : Low 1 z₂) :
    Low 3 (Tensor.Resonance.core D e V B q τ x r₀ r₁ r₂ z₀ z₁ z₂) := by
  have dx := hD.mul hx
  have ex := he.mul hx
  have N := (hB.mul hτ).add (hV.mul hx)
  have U₀ := (((N.mul ha).sub hB).weaken (b:=1) (by decide)).sub (hq.mul hi)
  have U₁ := (((N.mul hb).sub hB).weaken (b:=1) (by decide)).sub (hq.mul hj)
  have U₂ := (((N.mul hc).sub hB).weaken (b:=1) (by decide)).sub (hq.mul hk)
  have H₀ := (Low.one.add (dx.mul ha)).weaken (b:=1) (by decide)
  have H₁ := (Low.one.add (dx.mul hb)).weaken (b:=1) (by decide)
  have H₂ := (Low.one.add (dx.mul hc)).weaken (b:=1) (by decide)
  have P₀ := ex.mul ((ha.mul hj).add (hb.mul hi))
  have P₁ := ex.mul ((hb.mul hk).add (hc.mul hj))
  have P₂ := ex.mul ((hc.mul hi).add (ha.mul hk))
  have H := ((H₀.mul H₁).mul H₂).sub ((H₀.mul U₁).mul U₂)
  have M := (H.sub ((H₁.mul U₂).mul U₀)).sub ((H₂.mul U₀).mul U₁)
  have htwo : Low 0 (2 : Rep (Coeff K)) := (Close.two (k:=0) (t:=0)).left
  have S := M.sub (((htwo.mul U₀).mul U₁).mul U₂)
  exact ((S.add ((P₀.mul (H₂.add U₂)).weaken (by decide))).add
    ((P₁.mul (H₀.add U₀)).weaken (by decide))).add ((P₂.mul (H₁.add U₁)).weaken (by decide))

theorem activeFrozen_low (k : ℕ) : Low 3 (activeFrozen K k) := by
  have h (i : Fin 6) : Low 0 (param i : Rep (Coeff K)) :=
    (Close.basic (k:=0) (t:=0) _).left
  have ht : Low 0 (tau : Rep (Coeff K)) := (Close.basic (k:=0) (t:=0) _).left
  exact core_low (h 0) (h 1) (h 2) (h 3) (h 4) ht (Low.C (ProjectionMoments.cc _))
    (pole_low 0 _) (pole_low 1 _) (pole_low 2 _)
    (jump_low 0 k) (jump_low 1 k) (jump_low 2 k)

theorem activeFrozen_power_low (k j : ℕ) : Low (3*j) ((activeFrozen K k)^j) :=
  (activeFrozen_low k).pow j

private theorem activeFactor_close (k t : ℕ) :
    Close k t 0 (activeFactor K k t) 1 := by
  unfold activeFactor
  suffices h : ∀ s : Finset (Fin 3), Close k t 0
      (∏ i ∈ s, if i.val < k then C (1 - ProjectionMoments.V i ^ t) else 1 : Rep (Coeff K)) 1
    from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Close.one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    split
    next h =>
      have hV : ProjectionMoments.Bounded ((ProjectionMoments.V i)^t : Coeff K) 0 := by
        simpa using (ProjectionMoments.vc (R:=K[T;T⁻¹]) i).pow t
      have hz : Close k t 0 (C (1-ProjectionMoments.V i^t) : Rep (Coeff K)) 1 := by
        refine Close.single 0 ?_ ProjectionMoments.bounded_one ?_
        · rw [sub_eq_add_neg]
          exact ProjectionMoments.bounded_one.add hV.neg
        · rw [show (1-ProjectionMoments.V i^t : Coeff K)-1 = -ProjectionMoments.V i^t by abel]
          exact (high_v i h t le_rfl).neg
      simpa only [one_mul] using hz.mul ih
    next => rw [one_mul]; exact ih

end Base
section
variable {K : Type*} [Field K]

theorem contract_active (n k t : ℕ) (ht : 3*n < t) (d : Deg) :
    contract K k 0 ((logSum n (logWeight K) (activeFactor K k t * activeFrozen K k)).coeff d) =
      contract K k 0 ((logSum n (logWeight K) (activeFrozen K k)).coeff d) := by
  have hf : Close k t 3 (activeFactor K k t * activeFrozen K k) (activeFrozen K k) := by
    simpa only [one_mul] using (activeFactor_close (K:=K) k t).mul
      (Close.eq (activeFrozen_low k))
  have hg := hf.logSum n
  have h := (hg.tail d).zero_contract ht.le 0
  rwa [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,map_sub,sub_eq_zero] at h

end
end Turns.Reversal.Straight.Mark.Projection
