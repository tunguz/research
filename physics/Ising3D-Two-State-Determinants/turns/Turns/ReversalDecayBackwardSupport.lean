import Turns.ReversalDecayBackwardPowers
import Turns.LogDetSupport
import Turns.ReversalWalkTensorMap

/-!
# Support of perturbations of the straight determinant

Use the principal minors to select a single representing monomial for
each pair (length, displacement). The choice occurs *after* coefficient
collection, so that cancellation may create extra divisibility without
any divisibility of individual principal minors.
-/

noncomputable section
namespace Turns.Decay.Backward

open PowerSeries Walk ReversalTensor

variable {R S : Type*} [CommRing R] [CommRing S]

def straightRule (a d : R) : Blocks R :=
  rule !![a, -d; 1, 0] 0 (fun _ _ ↦ 0)

theorem base_det (a d : R) :
    base a d = LogDet.detSeries (Walk.symbol (straightRule a d)) :=
  (companion_det a d).symm

private theorem count_bound (s : Finset State) (u : Ray) :
    (s.filter (fun i ↦ i.1 = u)).card ≤ 2*1 := by
  calc
    _ ≤ (Finset.univ.filter (fun i : State ↦ i.1 = u)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = 2*1 := by
      have h : (∑ i : State, if i.1 = u then 1 else (0:ℕ)) = 2*1 := by
        rw [Fintype.sum_prod_type]; simp
      rw [Finset.sum_boole] at h
      simpa using h

def Term.fromStates (s : Finset State) : Term (Fin 3) where
  j := 1
  r i := (s.filter (fun k ↦ k.1 = (i,true))).card
  s i := (s.filter (fun k ↦ k.1 = (i,false))).card
  hr i := count_bound s (i,true)
  hs i := count_bound s (i,false)

theorem Term.monomial_states (s : Finset State) :
    (Term.fromStates s).monomial (R := R) = ∏ k ∈ s, weight k.1.2 k.1.1 := by
  have h := Finset.prod_fiberwise' s Prod.fst (fun v : Ray ↦ weight (R := R) v.2 v.1)
  rw [← h, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Finset.prod_const, monomial, fromStates]

/-- A key for the collected coefficient of a monomial. -/
def key (s : Finset State) : ℕ × Site :=
  (s.card, ∑ i ∈ s, Walk.step i.1)

theorem Term.states_eq (s : Finset State) (w : R) :
    scalar w * (Term.fromStates s).monomial =
      C (AddMonoidAlgebra.single (key s).2 w) * X^(key s).1 := by
  rw [monomial_states]
  simp only [weight, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, key]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, mul_left_comm, mul_comm]
  congr 1
  change C (AddMonoidAlgebra.single 0 w) * C _ = _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- The finite set of all possible lengths and displacements, independent
of the coefficient ring and the blocks. -/
def keys : Finset (ℕ × Site) := Finset.univ.image key

def Supported (P : (Walk.Laurent R)⟦X⟧) : Prop :=
  ∀ n v, (coeff n P).coeff v ≠ 0 → (n,v) ∈ keys

theorem support_det (T : Blocks R) :
    Supported (LogDet.detSeries (Walk.symbol T)) := by
  intro n v h
  generalize he : LogDet.detSeries (Walk.symbol T) = P at h
  obtain ⟨s, hn, hv⟩ := LogDet.detSeries_support (fun i : State ↦ Walk.step i.1)
    (Matrix.of fun i j : State ↦ T i.1 j.1 i.2 j.2) n v P he.symm h
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, Prod.ext hn hv⟩

theorem support_sub (T : Blocks R) (a d : R) :
    Supported (LogDet.detSeries (Walk.symbol T) - base a d) := by
  intro n v h
  rw [base_det, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h
  by_cases hT : (coeff n (LogDet.detSeries (Walk.symbol T))).coeff v = 0
  · apply support_det (straightRule a d) n v
    intro hV
    exact h (by rw [hT, hV, sub_zero])
  · exact support_det _ n v hT

/-- This transfer only needs an injective coefficient map and nonzero
common scale, without integral entries for any of the original blocks. -/
theorem support_normalized [IsDomain S] {T : Blocks S} {a d : S}
    (φ : R →+* S) (hφ : Function.Injective φ)
    {π : S} (hπ : π ≠ 0) {E : (Walk.Laurent R)⟦X⟧}
    (hE : scalar π * PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) E =
      LogDet.detSeries (Walk.symbol T) - base a d) : Supported E := by
  intro n v h
  apply support_sub T a d n v
  rw [← hE]
  rw [show scalar π = C (AddMonoidAlgebra.single (0:Site) π) from rfl]
  rw [coeff_C_mul, AddMonoidAlgebra.coeff_single_zero_mul, coeff_map,
    AddMonoidAlgebra.coeff_mapRingHom]
  exact mul_ne_zero hπ (by simpa only [map_zero] using hφ.ne h)

private theorem exists_states (k : keys) : ∃ s, key s = k.val := by
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp k.property
  exact ⟨s, hs⟩

def representative (k : keys) : Term (Fin 3) :=
  Term.fromStates (Classical.choose (exists_states k))

theorem representative_j (k : keys) : (representative k).j = 1 := rfl

theorem representative_eq (k : keys) (w : R) :
    scalar w * (representative k).monomial =
      C (AddMonoidAlgebra.single k.val.2 w) * X^k.val.1 := by
  rw [representative, Term.states_eq, Classical.choose_spec (exists_states k)]

private theorem finite_expansion {s : Finset (ℕ × Site)} {E : (Walk.Laurent R)⟦X⟧}
    (hE : ∀ n v, (coeff n E).coeff v ≠ 0 → (n,v) ∈ s) :
    E = ∑ k : s, C (AddMonoidAlgebra.single k.val.2 ((coeff k.val.1 E).coeff k.val.2)) *
      X^k.val.1 := by
  rw [Finset.sum_coe_sort s
    (fun k ↦ C (AddMonoidAlgebra.single k.2 ((coeff k.1 E).coeff k.2)) * X^k.1)]
  ext n v
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h (k : ℕ × Site) :
      (coeff n (C (AddMonoidAlgebra.single k.2 ((coeff k.1 E).coeff k.2)) * X^k.1)).coeff v =
      if k = (n,v) then (coeff n E).coeff v else 0 := by
    rw [coeff_C_mul_X_pow]
    rcases k with ⟨m, g⟩
    by_cases hm : n = m <;> by_cases hg : g = v <;>
      simp [hm, hg, AddMonoidAlgebra.coeff_single, eq_comm]; grind
  simp only [h, Finset.sum_ite_eq']
  by_cases hk : (n,v) ∈ s
  · simp [hk]
  · simp [hk, not_ne_iff.mp (mt (hE n v) hk)]

theorem Supported.expansion {E : (Walk.Laurent R)⟦X⟧} (hE : Supported E) :
    E = ∑ k : keys, scalar ((coeff k.val.1 E).coeff k.val.2) * (representative k).monomial := by
  simp only [representative_eq]
  exact finite_expansion hE

/-- Backwards lemma for the determinant. The normalized perturbation E is
integral, although the blocks of T need only lie in the larger domain S.
At each Taylor degree the equality in `he` uses exactly that degree's
coefficient of the Laurent fraction. -/
theorem zero_of_det_levels {I : Ideal R} [IsHausdorff I R] [IsDomain S]
    {a d : R} (hd : IsUnit d) {T : Blocks S} {π : S} (hπ : π ≠ 0)
    (φ : R →+* S) (hφ : Function.Injective φ)
    {E : (Walk.Laurent R)⟦X⟧}
    (hE : scalar π * PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) E =
      LogDet.detSeries (Walk.symbol T) - base (φ a) (φ d))
    {f : R⟦X⟧} (hf : Decays I f) (hc : constantCoeff f = 0)
    {c : ℕ → R} (e : ℕ) (hw : ∀ j, c j ∈ I ^ (j - e * (1 + Nat.log 3 j)))
    (he : ∀ n, HasAdicSum I
      (fun j ↦ c j * coeff (2*n) (Moment.ct R ((E * invOfUnit (base a d) 1)^j)))
      (coeff n f)) : f = 0 :=
  zero_of_perturbation hd representative_j
    (support_normalized φ hφ hπ hE).expansion hf hc e hw he

end Turns.Decay.Backward
