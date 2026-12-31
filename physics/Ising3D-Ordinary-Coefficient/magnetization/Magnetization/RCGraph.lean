import Magnetization.SpinGraph
import Ising.Shared.Lattice.Currents.CurrentExpansion

/-! The ghost graph of a spin system with one orientation chosen per bond. -/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {V : Type}

/-- The oriented list of bonds has no loops and contains each undirected edge at most once. -/
structure Oriented (E : Finset (V × V)) : Prop where
  nodiag : ∀ e ∈ E, e.1 ≠ e.2
  inj : Set.InjOn (fun e : V × V => s(e.1, e.2)) ↑E

/-- Lift a set of physical sites, without a ghost. -/
def sites (A : Finset V) : Finset (Option V) := A.map Function.Embedding.some

/-- Forget the ghost. -/
def real (S : Finset (Option V)) : Finset V := S.eraseNone

def bond (e : V × V) : Sym2 (Option V) := s(some e.1, some e.2)

def spoke (i : V) : Sym2 (Option V) := s(some i, none)

variable [DecidableEq V]

/-- A set of sites together with the single ghost vertex. -/
def full (A : Finset V) : Finset (Option V) := insert none (sites A)

/-- The induced graph includes ghost edges precisely when the ghost is present. -/
def bonds (E : Finset (V × V)) (S : Finset (Option V)) : Finset (Sym2 (Option V)) :=
  (edges E (real S)).image bond ∪ (if none ∈ S then (real S).image spoke else ∅)

/-- Lattice bonds have coupling K, ghost bonds coupling h. -/
def J (K h : ℝ) (e : Sym2 (Option V)) : ℝ := if none ∈ e then h else K

/-- Two equal marks cancel. -/
def marks {W : Type} [DecidableEq W] (i j : W) : Set W := if i = j then ∅ else {i, j}

@[simp] theorem marks_self {W : Type} [DecidableEq W] (i : W) : marks i i = ∅ := by
  simp [marks]

variable {A B : Finset V} {S : Finset (Option V)} {i : V}

omit [DecidableEq V] in
@[simp] theorem mem_sites : some i ∈ sites A ↔ i ∈ A := by simp [sites]
omit [DecidableEq V] in
@[simp] theorem none_notMem_sites : none ∉ sites A := by simp [sites]
@[simp] theorem mem_full : some i ∈ full A ↔ i ∈ A := by simp [full]
@[simp] theorem none_mem_full : none ∈ full A := by simp [full]
omit [DecidableEq V] in
@[simp] theorem mem_real : i ∈ real S ↔ some i ∈ S := mem_eraseNone
omit [DecidableEq V] in
@[simp] theorem real_sites (A : Finset V) : real (sites A) = A := by ext; simp
@[simp] theorem real_full (A : Finset V) : real (full A) = A := by ext; simp
omit [DecidableEq V] in
@[simp] theorem card_sites (A : Finset V) : (sites A).card = A.card := by simp [sites]
@[simp] theorem card_full (A : Finset V) : (full A).card = A.card + 1 := by simp [full]

omit [DecidableEq V] in
theorem sites_real (hs : none ∉ S) : sites (real S) = S := by
  ext (_|x) <;> simp [hs]

theorem full_real (hs : none ∈ S) : full (real S) = S := by
  ext (_|x) <;> simp [hs]

omit [DecidableEq V] in
@[simp] theorem sites_inj : sites A = sites B ↔ A = B :=
  ⟨fun h => by simpa using congrArg real h, congrArg sites⟩

@[simp] theorem full_inj : full A = full B ↔ A = B :=
  ⟨fun h => by simpa using congrArg real h, congrArg full⟩

omit [DecidableEq V] in
@[simp] theorem sites_subset : sites A ⊆ S ↔ A ⊆ real S := by
  constructor
  · exact fun h _ hx => mem_real.mpr (h (mem_sites.mpr hx))
  · rintro h (_|x) hx
    · exact (none_notMem_sites hx).elim
    · exact mem_real.mp (h (mem_sites.mp hx))

@[simp] theorem full_subset : full A ⊆ S ↔ none ∈ S ∧ A ⊆ real S := by
  rw [full, insert_subset_iff, sites_subset]

@[simp] theorem sites_sdiff_sites (A B : Finset V) : sites A \ sites B = sites (A \ B) := by
  ext (_|x) <;> simp

@[simp] theorem full_sdiff_sites (A B : Finset V) : full A \ sites B = full (A \ B) := by
  ext (_|x) <;> simp

@[simp] theorem full_sdiff_full (A B : Finset V) : full A \ full B = sites (A \ B) := by
  ext (_|x) <;> simp

@[simp] theorem sites_sdiff_full (A B : Finset V) : sites A \ full B = sites (A \ B) := by
  ext (_|x) <;> simp

omit [DecidableEq V] in
@[simp] theorem disjoint_sites : Disjoint (sites A) S ↔ Disjoint A (real S) := by
  simp [disjoint_left, Option.forall]

@[simp] theorem disjoint_full_sites : Disjoint (full A) (sites B) ↔ Disjoint A B := by
  rw [disjoint_comm, disjoint_sites, real_full, disjoint_comm]

theorem bonds_sites (E : Finset (V × V)) (A : Finset V) :
    bonds E (sites A) = (edges E A).image bond := by simp [bonds]

theorem bonds_full (E : Finset (V × V)) (A : Finset V) :
    bonds E (full A) = (edges E A).image bond ∪ A.image spoke := by simp [bonds]

theorem J_nn {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (e : Sym2 (Option V)) : 0 ≤ J K h e := by
  unfold J
  split <;> assumption

@[simp] theorem J_bond (K h : ℝ) (e : V × V) : J K h (bond e) = K := by
  simp [J, bond, Sym2.mem_iff]

@[simp] theorem J_spoke (K h : ℝ) (i : V) : J K h (spoke i) = h := by
  simp [J, spoke, Sym2.mem_iff]

theorem bonds_valid (E : Finset (V × V)) (hE : Oriented E) (S : Finset (Option V)) :
    ∀ e ∈ bonds E S, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by
  intro e he
  rcases mem_union.mp he with hb | hs
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨hxE, hx1, hx2⟩ := mem_filter.mp hx
    refine ⟨by simp [bond, hE.nodiag x hxE], ?_⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_real.mp hx1
    · exact mem_real.mp hx2
  · split_ifs at hs with hg
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
      refine ⟨by simp [spoke], ?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact mem_real.mp hx
      · exact hg
    · simp at hs

omit [DecidableEq V] in
theorem Oriented.bond_inj {E : Finset (V × V)} (hE : Oriented E) :
    Set.InjOn (@bond V) ↑E := by
  intro a ha b hb h
  apply hE.inj ha hb
  simpa only [bond, Sym2.eq_iff, Option.some.injEq] using h

omit [DecidableEq V] in
theorem spoke_inj : Function.Injective (@spoke V) := by
  intro x y h
  simpa [spoke, Sym2.eq_iff] using h

theorem bond_spoke_disjoint (E : Finset (V × V)) (A : Finset V) :
    Disjoint (E.image bond) (A.image spoke) := by
  rw [disjoint_left]
  intro e he hs
  obtain ⟨x, _, rfl⟩ := mem_image.mp he
  obtain ⟨i, _, hi⟩ := mem_image.mp hs
  simp [spoke, bond] at hi

omit [DecidableEq V] in
theorem sum_sites (A : Finset V) (f : Finset (Option V) → ℝ) :
    ∑ S ∈ (sites A).powerset, f S = ∑ s ∈ A.powerset, f (sites s) := by
  refine sum_nbij' real sites ?_ (fun s hs => by simpa using hs) ?_ (fun _ _ => real_sites _) ?_
  · intro S hs
    exact mem_powerset.mpr fun _ hx => mem_sites.mp (mem_powerset.mp hs (mem_real.mp hx))
  · exact fun _ hs => sites_real (fun h => none_notMem_sites (mem_powerset.mp hs h))
  · intro S hs
    rw [sites_real (fun h => none_notMem_sites (mem_powerset.mp hs h))]

theorem sum_full (A : Finset V) (f : Finset (Option V) → ℝ) :
    ∑ S ∈ (full A).powerset, f S =
      (∑ s ∈ A.powerset, f (sites s)) + ∑ s ∈ A.powerset, f (full s) := by
  rw [full, sum_powerset_insert none_notMem_sites, sum_sites, sum_sites]
  rfl

end Magnetization.RC
