import Magnetization.RCInduced
import Magnetization.RCSpin
import Magnetization.RCComponents
import Magnetization.RCCut
import Magnetization.Link

/-!
# The marked component and the spin expansion

Cutting the current at its first component and expanding the spin numerator
by its first active component give the same convolution. Its diagonal
coefficient is the vacuum partition function of the empty graph.
Uniqueness of this finite recursion identifies the two connected weights
including the power of two from normalized spin counting.
-/

namespace Magnetization.RC

open Ising3D Finset SpinGraph

variable {V : Type} [DecidableEq V]

/-- In a subset convolution the value of the unknown function at the whole
set is determined by its values on proper subsets. The predicate allows
one to restrict throughout to sets containing prescribed marks. -/
theorem convolution_unique_on (P : Finset V → Prop) [DecidablePred P]
    (f g z : Finset V → ℝ) (hz : z ∅ ≠ 0)
    (he : ∀ A : Finset V, P A →
      (∑ S ∈ A.powerset, if P S then f S * z (A \ S) else 0) =
        ∑ S ∈ A.powerset, if P S then g S * z (A \ S) else 0)
    (A : Finset V) (hA : P A) : f A = g A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have h := he A hA
    have hp :
        (∑ S ∈ A.powerset.erase A, if P S then f S * z (A \ S) else 0) =
          ∑ S ∈ A.powerset.erase A, if P S then g S * z (A \ S) else 0 := by
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨hne, hs⟩ := mem_erase.mp hS
      have hss := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩
      split
      · rw [ih S hss (by assumption)]
      · rfl
    rw [← sum_erase_add _ _ (mem_powerset_self A), hp,
      ← sum_erase_add _ (fun S => if P S then g S * z (A \ S) else 0) (mem_powerset_self A),
      add_right_inj, ite_eq_left hA, ite_eq_left hA, sdiff_self] at h
    exact mul_right_cancel₀ hz h

theorem convolution_unique (f g z : Finset V → ℝ) (hz : z ∅ ≠ 0)
    (he : ∀ A : Finset V,
      (∑ S ∈ A.powerset, f S * z (A \ S)) = ∑ S ∈ A.powerset, g S * z (A \ S))
    (A : Finset V) : f A = g A :=
  convolution_unique_on (fun _ => True) f g z hz (fun B _ => by simpa using he B) A trivial

private theorem event_sites (E : Finset (V × V)) (K h : ℝ) (T : Finset V)
    (M : Set (Option V)) (P : SimpleGraph (Option V) → Prop) :
    event (bonds E (sites T)) (J K h) M P =
      event (bonds E (sites T)) (J K 0) M P := by
  have hw : currentWeight (bonds E (sites T)) (J K h) =
      currentWeight (bonds E (sites T)) (J K 0) := by
    funext n
    refine prod_congr rfl fun e _ => ?_
    have hn : none ∉ e.val := fun hn =>
      none_notMem_sites (((mem_bonds E (sites T) e.val).mp e.property).2 none hn)
    simp [J, hn]
  rw [event, hw, event]

/-- The marked component has internal mass `L`, and its exterior is an
independent vacuum. The ambient graph may or may not contain the ghost. -/
theorem component_L (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset (Option V)) (T : Finset V) (i j : V)
    (ht : sites T ⊆ A) (hi : i ∈ T) (hj : j ∈ T) :
    event (bonds E A) (J K h) (marks (some i) (some j)) (component (some i) (sites T)) =
      L E K T i j * Z E K h (A \ sites T) := by
  have hM : marks (some i) (some j) ⊆ (sites T : Set (Option V)) := by
    unfold marks
    split
    · exact Set.empty_subset _
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact mem_sites.mpr hi
      · rw [Set.mem_singleton_iff.mp hx]
        exact mem_sites.mpr hj
  have hc : component (some i) (sites T) = fun G =>
      closed (sites T) G ∧ conn (sites T) (internal (sites T) G) :=
    funext fun G => propext (component_iff _ _ _ (mem_sites.mpr hi))
  rw [hc, event_cut _ _ _ _ hM (fun e _ => J_nn hK hh e) (conn (sites T)),
    inner_bonds E ht, outer_bonds, event_sites]
  rfl

/-- A rooted event outside the root is impossible for every current. -/
theorem event_component_notMem {W : Type} (B : Finset (Sym2 W)) (J : Sym2 W → ℝ)
    (M : Set W) (i : W) (S : Finset W) (hi : i ∉ S) : event B J M (component i S) = 0 := by
  unfold event
  refine Eq.trans (tsum_congr ?_) tsum_zero
  exact fun _ => Set.indicator_of_notMem (fun h => hi ((h.2 i).mp .rfl)) _

/-- Exactly the mass of the marked sector with first component `T`, divided
by the vacuum partition function of the full graph. -/
theorem w_eq_event_all (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (i j : V) (ht : T ⊆ A) :
    w E K h A T i j =
      event (bonds E (full A)) (J K h) (marks (some i) (some j))
        (component (some i) (sites T)) / Z E K h (full A) := by
  unfold w
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · have hsub : sites T ⊆ full A := by simpa using ht
      rw [ite_eq_left ⟨hi, hj⟩, component_L E hK hh _ T i j hsub hi hj, full_sdiff_sites]
    · rw [event_marks_component_zero _ _ _ _ _ (fun e he => (bonds_valid E hE _ e he).1)
        (mt mem_sites.mp hj)]
      simp [hj]
  · rw [event_component_notMem _ _ _ _ _ (mt mem_sites.mp hi)]
    simp [hi]

theorem w_eq_event (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (i j : V) (ht : T ⊆ A) (_hj : j ∈ T) :
    w E K h A T i j =
      event (bonds E (full A)) (J K h) (marks (some i) (some j))
        (component (some i) (sites T)) / Z E K h (full A) :=
  w_eq_event_all E hE hK hh A T i j ht

/-- The two-point current partition sum is a convolution of connected
marked mass with the vacuum partition function of the complement. -/
theorem L_sum (E : Finset (V × V)) (hE : Oriented E) {K : ℝ} (hK : 0 ≤ K)
    (A : Finset V) (i j : V) (hi : i ∈ A) :
    currentSum (bonds E (sites A)) (J K 0) (marks (some i) (some j)) =
      ∑ T ∈ A.powerset, if i ∈ T ∧ j ∈ T then L E K T i j * Z E K 0 (sites (A \ T)) else 0 := by
  have hv := bonds_valid E hE (sites A)
  rw [event_components _ _ _ (sites A) (some i) (mem_sites.mpr hi)
    (fun e he => (hv e he).2) (fun e _ => J_nn hK le_rfl e), sum_sites]
  refine sum_congr rfl fun T hT => ?_
  have ht : sites T ⊆ sites A := by simpa using mem_powerset.mp hT
  by_cases hit : i ∈ T
  · rw [ite_eq_left (mem_sites.mpr hit)]
    by_cases hjt : j ∈ T
    · rw [component_L E hK le_rfl _ T i j ht hit hjt, sites_sdiff_sites,
        ite_eq_left ⟨hit, hjt⟩]
    · rw [event_marks_component_zero _ _ _ _ _ (fun e he => (hv e he).1)
        (mt mem_sites.mp hjt)]
      simp [hjt]
  · simp [hit]

open Classical in
private theorem link_notMem (E : Finset (V × V)) (K : ℝ) (T : Finset V)
    (i j : V) (hi : i ∉ T) : link E K T i j = 0 :=
  sum_eq_zero fun _ hF => (hi ((mem_filter.mp hF).2.1 (mem_singleton_self i))).elim

private theorem normalize_split (A T : Finset V) (ht : T ⊆ A) (a b : ℝ) :
    a / 2 ^ T.card * (b / 2 ^ (A \ T).card) = a * b / 2 ^ A.card := by
  rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ T.card), ← pow_add, card_sdiff_add_card_eq_card ht]

/-- The connected marked mass has the normalized spin expansion. The proof
uses no choice of a path or a spanning tree in the connected graph. -/
theorem L_eq_link (E : Finset (V × V)) (hE : Oriented E) {K : ℝ} (hK : 0 ≤ K)
    (T : Finset V) (i j : V) (hi : i ∈ T) (hj : j ∈ T) :
    L E K T i j = link E K T i j / (2 : ℝ) ^ T.card := by
  refine convolution_unique_on (fun S => i ∈ S ∧ j ∈ S)
    (fun S => L E K S i j) (fun S => link E K S i j / (2 : ℝ) ^ S.card)
    (fun S => Z E K 0 (sites S)) ?_ ?_ T ⟨hi, hj⟩
  · exact (currentSum_empty_pos _ _ (fun e _ => J_nn hK le_rfl e)).ne'
  · rintro A ⟨hia, hja⟩
    rw [← L_sum E hE hK A i j hia, pair_sites E hE hK le_rfl A i j hia hja,
      link_sum E K A i j hia hja, Finset.sum_div]
    refine sum_congr rfl fun S hS => ?_
    by_cases hjs : j ∈ S
    · rw [ite_eq_left hjs]
      by_cases his : i ∈ S
      · rw [ite_eq_left ⟨his, hjs⟩, Z, Z_sites E hE hK le_rfl,
          normalize_split A S (mem_powerset.mp hS)]
      · simp [his, link_notMem E K S i j his]
    · simp [hjs]

/-- The same normalized weight occurs in the spin covariance formula.
The root can be outside `T`, in which case both sides vanish. -/
theorem w_eq_mass (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (i j : V) (ht : T ⊆ A) (hj : j ∈ T) :
    w E K h A T i j = mass E K h A T i j := by
  by_cases hi : i ∈ T
  · rw [w, ite_eq_left ⟨hi, hj⟩, L_eq_link E hE hK T i j hi hj, Z, Z,
      Z_full E hE hK hh, Z_full E hE hK hh, normalize_split A T ht,
      div_div_div_cancel_right₀ (by positivity), mass]
  · simp [w, mass, hi, link_notMem E K T i j hi]

end Magnetization.RC
