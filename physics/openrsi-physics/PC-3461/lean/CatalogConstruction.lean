import CatalogInput

/- Every admissible shooting triple works on every lens quotient. Reduction after construction recovers the specified class. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

open Original PC3461.Field
variable {Λ : ℝ}

def build (hl : Λ < 0) (f : Full M) (t : Twisted M) (q : (ZMod m)ˣ) : Input Λ where
  H := Horizon q
  A := Created.atlas hl f t q
  law := (created hl f t q).1
  W := S3
  compact := Spherical.compact
  simple := Spherical.simple
  paths := Spherical.local_paths
  π := orbit q
  cover := covering q
  onto := orbit_surj q

theorem build_code (hl : Λ < 0) (f : Full M) (t : Twisted M) (q : (ZMod m)ˣ) :
    synchronized.r ((build hl f t q).code hl) (entry t q) := by
  let X := build hl f t q
  have h : X.pair X := (X.pair_iff X hl).mpr (synchronized.refl _)
  have e := (Created.comparison (X.data hl) hl f t q).1.mp h
  exact (matched (X.data hl).complete.2.1 t).mp e

theorem onto_entries (hl : Λ < 0) (c : Entry) :
    ∃ X : Input Λ, synchronized.r (X.code hl) c := by
  obtain ⟨M,f,t,e⟩ := c.1.gives
  have u : entry t c.2.residue = c := Prod.ext e rfl
  exact ⟨build hl f t c.2.residue, u ▸ build_code hl f t c.2.residue⟩

theorem forget_label {c d : Entry} (h : synchronized.r c d) :
    unordered.r c.1 d.1 := by
  rcases h with rfl|rfl
  exact .inl rfl
  exact .inr rfl

theorem onto_points (hl : Λ < 0) (p : Point) :
    ∃ X : Input Λ, unordered.r (X.code hl).1 p := by
  obtain ⟨X,e⟩ := onto_entries hl (p,tag (1 : (ZMod 1)ˣ))
  exact ⟨X,forget_label e⟩

theorem eq_K {X Y : Point} (h : unordered.r X Y) : X.K = Y.K := by
  rcases h with rfl|rfl <;> rfl

theorem eq_locus {X Y : Point} (h : unordered.r X Y) : X.onKerr ↔ Y.onKerr := by
  rcases h with rfl|rfl
  · exact Iff.rfl
  · exact Y.invariant

theorem eq_order {c d : Entry} (h : synchronized.r c d) : c.2.order = d.2.order := by
  rcases h with rfl|rfl <;> rfl

#print axioms build_code
#print axioms onto_entries
#print axioms forget_label
#print axioms onto_points
#print axioms eq_K
#print axioms eq_locus
#print axioms eq_order
end PC3461.Catalog
end
