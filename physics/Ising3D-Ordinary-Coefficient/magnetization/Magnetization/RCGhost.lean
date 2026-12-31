import Magnetization.RCInduced
import Magnetization.RCCut
import Magnetization.RCComponents
import Magnetization.RCSpin
import Magnetization.RCCount
import Magnetization.BTestLaw

/-!
# Factoring the ghost component

The two currents may live on different graphs. On an exact ghost component
they are two vacua. The exterior of the first current retains any prescribed
marks. Applying this with equal graphs, empty marks and no forbidden sites
gives a triangular system that identifies the connected mass with the spin
expansion coefficient.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {V : Type} [DecidableEq V]

theorem U_doubled (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (S : Finset V) :
    U E K h S = 2 / (2 : ℝ) ^ (S.card + 1) *
      event (bonds E (full S)) (fun e => 2 * J K h e) ∅ (conn (full S)) := by
  rw [U, mixed_eq_doubleCurrentWeight,
    connected_double_eq _ _ _ (bonds_valid E hE _) ⟨none, none_mem_full⟩
      (fun e _ => J_nn hK hh e), card_full]

/-- Factor the exact ghost component in the mixed or marked sector.
The two exterior partitions are on real vertices only. -/
theorem ghost_component (E : Finset (V × V))
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A B S : Finset V)
    (ha : S ⊆ A) (hb : S ⊆ B) (M : Set (Option V)) (hm : ∀ x ∈ M, x ∉ full S) :
    mixedMarked (bonds E (full A)) (bonds E (full B)) (J K h) M (component none (full S)) =
      U E K h S * currentSum (bonds E (sites (A \ S))) (J K h) M * Z E K h (sites (B \ S)) := by
  have eq : component none (full S) =
      fun G => closed (full S) G ∧ conn (full S) (internal (full S) G) :=
    funext fun G => propext (component_iff _ _ G none_mem_full)
  rw [eq, mixedMarked_cut _ _ _ _ _ hm (fun e _ => J_nn hK hh e) (fun e _ => J_nn hK hh e)
    (conn (full S)), inner_bonds E (show full S ⊆ full A by simpa),
    inner_bonds E (show full S ⊆ full B by simpa), outer_bonds, outer_bonds,
    full_sdiff_full, full_sdiff_full]
  rfl

/-- Decomposition over all ghost components avoiding the prescribed real sites.
Both exterior graphs and the possible sources are explicit. -/
theorem ghost_split (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A B T : Finset V)
    (hb : B ⊆ A) (ht : A \ T ⊆ B) (M : Set (Option V)) (hm : M ⊆ sites T) :
    mixedMarked (bonds E (full A)) (bonds E (full B)) (J K h) M
        (fun G => ∀ x ∈ sites T, ¬ G.Reachable none x) =
      ∑ S ∈ (A \ T).powerset, U E K h S *
        currentSum (bonds E (sites (A \ S))) (J K h) M * Z E K h (sites (B \ S)) := by
  have hb' : full B ⊆ full A := by simpa
  rw [mixedMarked_components _ _ _ _ (full A) _ _ none_mem_full
    (fun e he => (bonds_valid E hE _ _ he).2)
    (fun e he v hv => hb' ((bonds_valid E hE _ _ he).2 v hv))
    (fun e _ => J_nn hK hh e) (fun e _ => J_nn hK hh e), full_sdiff_sites, sum_full]
  simp only [none_notMem_sites, none_mem_full, ↓reduceIte, sum_const_zero, zero_add]
  refine sum_congr rfl fun S hs => ?_
  have hsub := mem_powerset.mp hs
  refine ghost_component E hK hh A B S (hsub.trans sdiff_subset) (hsub.trans ht) M ?_
  intro x hx
  exact disjoint_right.mp (disjoint_full_sites.mpr (subset_sdiff.mp hsub).2) (hm hx)

/-- Total mass of two vacuum currents decomposed by their ghost component. -/
theorem U_sum (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) :
    Z E K h (full A) ^ 2 =
      ∑ S ∈ A.powerset, U E K h S * Z E K h (sites (A \ S)) ^ 2 := by
  have ht := ghost_split E hE hK hh A A ∅ Subset.rfl sdiff_subset ∅ (Set.empty_subset _)
  rw [mixedMarked_eq_doubleCurrentWeight] at ht
  simp only [sites, map_empty, notMem_empty, false_implies, forall_const,
    doubleCurrentWeight_true _ _ (fun e _ => J_nn hK hh e), sdiff_empty] at ht
  simpa only [Z, sites, sq, mul_assoc] using ht

/-- The mixed normalizer is the product of the two vacuum masses, including
when one real graph is empty. -/
theorem mixed_total (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, 0 ≤ J e) (hF : ∀ e ∈ F, 0 ≤ J e) :
    mixed E F J (fun _ => True) = currentSum E J ∅ * currentSum F J ∅ := by
  have he := (summable_currentWeight E J hE).indicator {n | currentSources E n = ∅}
  have hf := (summable_currentWeight F J hF).indicator {n | currentSources F n = ∅}
  rw [currentSum, currentSum, he.tsum_mul_tsum hf (he.mul_of_nonneg hf
    (Set.indicator_nonneg (fun n _ => currentWeight_nonneg E J hE n))
    (Set.indicator_nonneg (fun n _ => currentWeight_nonneg F J hF n)))]
  refine tsum_congr fun p => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true]
  split_ifs <;> simp_all

theorem Z_pos (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset (Option V)) : 0 < Z E K h A :=
  currentSum_empty_pos _ _ (fun e _ => J_nn hK hh e)

/-- The component expansion of the mixed missed-connection probability. -/
theorem D_sum (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) :
    D E K h A T = (∑ S ∈ (A \ T).powerset,
      U E K h S * Z E K h (sites (A \ S)) * Z E K h (sites ((A \ T) \ S))) /
      (Z E K h (full A) * Z E K h (full (A \ T))) :=
  congrArg (fun x => x / (Z E K h (full A) * Z E K h (full (A \ T))))
    (ghost_split E hE hK hh A (A \ T) T sdiff_subset Subset.rfl ∅ (Set.empty_subset _))

/-- The exact ghost law is supported on subsets of its own graph. -/
theorem p_of_not_subset (E : Finset (V × V)) (hE : Oriented E) (K h : ℝ)
    (A S : Finset V) (hs : ¬ S ⊆ A) : p E K h A S = 0 := by
  rw [p, doubleCurrentProb]
  suffices doubleCurrentWeight (bonds E (full A)) (J K h) ∅ ∅ (component none (full S)) = 0
    by rw [this, zero_div]
  unfold doubleCurrentWeight
  refine Eq.trans (tsum_congr ?_) tsum_zero
  intro z
  refine Set.indicator_of_notMem ?_ _
  intro hz
  have hc := closed_currentGraph _ (full A) (fun e he => (bonds_valid E hE _ _ he).2)
    (z.1 + z.2)
  exact hs fun x hx => mem_full.mp (hc.reachable none_mem_full
    ((hz.2.2 (some x)).mpr (mem_full.mpr hx))).1

theorem p_component (E : Finset (V × V))
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A S : Finset V) (hs : S ⊆ A) :
    p E K h A S = U E K h S * Z E K h (sites (A \ S)) ^ 2 / Z E K h (full A) ^ 2 := by
  rw [p, doubleCurrentProb, doubleCurrentWeight_true _ _ (fun e _ => J_nn hK hh e),
    ← mixedMarked_eq_doubleCurrentWeight, ghost_component E hK hh A A S hs hs ∅ (by simp),
    sq, sq, ← mul_assoc]
  rfl

end Magnetization.RC
