import Magnetization.RCBase
import Magnetization.RCGraph
import Magnetization.SpinLaws

/-!
# Induced graphs, rooted weights, and missed connections

The ghost is `none`. A set `S` of physical vertices is lifted to `sites S`
or `full S` according to whether the ghost belongs to the component.
-/

namespace Magnetization.RC

open Ising3D Finset Classical
noncomputable section
variable {V : Type} [DecidableEq V]

theorem mem_bonds (E : Finset (V × V)) (A : Finset (Option V)) (e : Sym2 (Option V)) :
    e ∈ bonds E A ↔ (e ∈ E.image bond ∨ ∃ i, spoke i = e) ∧ ∀ v ∈ e, v ∈ A := by
  rw [bonds, mem_union, mem_image]
  constructor
  · rintro (⟨b, hb, rfl⟩|hb)
    · obtain ⟨he, hx, hy⟩ := mem_filter.mp hb
      exact ⟨Or.inl (mem_image.mpr ⟨b, he, rfl⟩), by
        simpa [bond, Sym2.mem_iff] using And.intro (mem_real.mp hx) (mem_real.mp hy)⟩
    · split_ifs at hb with hn
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
        exact ⟨Or.inr ⟨i, rfl⟩, by
          simpa [spoke, Sym2.mem_iff] using And.intro (mem_real.mp hi) hn⟩
      · simp at hb
  · rintro ⟨h, ha⟩
    rcases h with hb | ⟨i, rfl⟩
    · obtain ⟨b, hbE, rfl⟩ := mem_image.mp hb
      exact Or.inl ⟨b, mem_filter.mpr ⟨hbE, mem_real.mpr (ha _ (Sym2.mem_mk_left _ _)),
        mem_real.mpr (ha _ (Sym2.mem_mk_right _ _))⟩, rfl⟩
    · right
      rw [ite_eq_left (ha _ (Sym2.mem_mk_right _ _))]
      exact mem_image.mpr ⟨i, mem_real.mpr (ha _ (Sym2.mem_mk_left _ _)), rfl⟩

theorem inner_bonds (E : Finset (V × V)) {A S : Finset (Option V)} (hs : S ⊆ A) :
    inner (bonds E A) S = bonds E S := by
  ext e
  rw [inner, mem_filter, mem_bonds, mem_bonds]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun v hv => hs (h.2 v hv)⟩, h.2⟩⟩

theorem outer_bonds (E : Finset (V × V)) (A S : Finset (Option V)) :
    outer (bonds E A) S = bonds E (A \ S) := by
  ext e
  rw [outer, mem_filter, mem_bonds, mem_bonds]
  exact ⟨fun h => ⟨h.1.1, fun v hv => mem_sdiff.mpr ⟨h.1.2 v hv, h.2 v hv⟩⟩,
    fun h => ⟨⟨h.1, fun v hv => (mem_sdiff.mp (h.2 v hv)).1⟩,
      fun v hv => (mem_sdiff.mp (h.2 v hv)).2⟩⟩

/-- Partition mass on an induced graph, with the ghost iff `none ∈ A`. -/
def Z (E : Finset (V × V)) (K h : ℝ) (A : Finset (Option V)) : ℝ :=
  currentSum (bonds E A) (J K h) ∅

/-- Connected current in the marked sector on a set of real vertices. -/
def L (E : Finset (V × V)) (K : ℝ) (T : Finset V) (i j : V) : ℝ :=
  event (bonds E (sites T)) (J K 0) (marks (some i) (some j)) (conn (sites T))

/-- Mass of two independent vacuum currents whose union connects the ghost
to every vertex of `S`, including the possibility `S = ∅`. -/
def U (E : Finset (V × V)) (K h : ℝ) (S : Finset V) : ℝ :=
  mixed (bonds E (full S)) (bonds E (full S)) (J K h) (conn (full S))

/-- The rooted weight vanishes unless both marks belong to the component. -/
def w (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) (i j : V) : ℝ :=
  if i ∈ T ∧ j ∈ T then L E K T i j * Z E K h (full (A \ T)) / Z E K h (full A) else 0

/-- The mixed probability of missing `T` from the ghost. -/
def D (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) : ℝ :=
  mixed (bonds E (full A)) (bonds E (full (A \ T))) (J K h)
    (fun G => ∀ x ∈ sites T, ¬ G.Reachable none x) /
    (Z E K h (full A) * Z E K h (full (A \ T)))

/-- Ghost component law of a pair of vacuum currents. -/
def p (E : Finset (V × V)) (K h : ℝ) (A S : Finset V) : ℝ :=
  doubleCurrentProb (bonds E (full A)) (J K h) ∅ ∅ (component none (full S))

end
end Magnetization.RC
