import CatalogKerr
import OriginalEquivalence

/- A genuine input carries arbitrary metric charts, a one-form and a torus action. Its isometry tests do not mark the action or the axes. -/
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

/-- The only field equation required is on the three-dimensional section.
A compact simply connected covering space supplies the spherical topology. -/
structure Input (Λ : ℝ) where
  H : Type
  [top : TopologicalSpace H]
  [haus : T2Space H]
  [act : AddAction Torus H]
  [ct : ContinuousVAdd Torus H]
  A : MetricAtlas H
  law : Intrinsic.HorizonEquation A Λ
  W : Type
  [topW : TopologicalSpace W]
  [compact : CompactSpace W]
  [simple : SimplyConnectedSpace W]
  [paths : LocallyPathConnectedSpace W]
  π : W → H
  cover : IsCoveringMap π
  onto : Function.Surjective π

attribute [instance] Input.top Input.haus Input.act Input.ct Input.topW Input.compact
  Input.simple Input.paths

namespace Input
variable (X Y : Input Λ)

abbrev F := Intrinsic.scalar X.A Λ

def data (hl : Λ < 0) : Reduction X.A Λ X.F :=
  (solution hl X.law X.cover X.onto).some

def code (hl : Λ < 0) : Entry :=
  entry (X.data hl).complete.2.1 (X.data hl).label

def pair := ∃ φ, HorizonIso X.A Y.A φ

def metric := ∃ φ, Original.Preserves X.A X.F Y.A Y.F φ

def sectionAt (v : ℝ) := ∃ φ : OpenPartialHomeomorph (Body X.H) (Body Y.H),
    (∀ p, (v,0,p) ∈ φ.source) ∧ PreservesOn X.A X.F Y.A Y.F φ

def patch := ∃ φ : OpenPartialHomeomorph (Body X.H) (Body Y.H),
    φ.source.Nonempty ∧ PreservesOn X.A X.F Y.A Y.F φ

theorem pair_iff (hl : Λ < 0) :
    X.pair Y ↔ synchronized.r (X.code hl) (Y.code hl) :=
  ((X.data hl).horizon_classification (Y.data hl)).trans (matched _ _)

theorem metric_iff (hl : Λ < 0) :
    X.metric Y ↔ synchronized.r (X.code hl) (Y.code hl) :=
  ((X.data hl).classification (Y.data hl)).trans (matched _ _)

theorem section_iff (hl : Λ < 0) (v : ℝ) :
    X.sectionAt Y v ↔ synchronized.r (X.code hl) (Y.code hl) :=
  ((X.data hl).section_classification (Y.data hl) v).trans (matched _ _)

theorem any_iff (hl : Λ < 0) (x : Body X.H) :
    (∃ φ : OpenPartialHomeomorph (Body X.H) (Body Y.H),
      x ∈ φ.source ∧ PreservesOn X.A X.F Y.A Y.F φ) ↔
      unordered.r (X.code hl).1 (Y.code hl).1 :=
  ((X.data hl).local_classification (Y.data hl) x).trans (profile (X.data hl).complete.2.1 (Y.data hl).complete.2.1)

theorem patch_iff (hl : Λ < 0) :
    X.patch Y ↔ unordered.r (X.code hl).1 (Y.code hl).1 := by
  constructor
  · rintro ⟨φ,⟨x,hx⟩,h⟩
    exact (X.any_iff Y hl x).mp ⟨φ,hx,h⟩
  intro h
  obtain ⟨p⟩ : Nonempty X.W := inferInstance
  obtain ⟨φ,x,v⟩ := (X.any_iff Y hl (0,0,X.π p)).mpr h
  exact ⟨φ,⟨_,x⟩,v⟩

theorem kerr (hl : Λ < 0) (q : (ZMod m)ˣ) (x : Body X.H) :
    (X.code hl).1.onKerr ↔ ∃ p : Kerr.Horizon, p.Λ = Λ ∧
      ∃ φ : OpenPartialHomeomorph (Body X.H) (Spacetime q),
      x ∈ φ.source ∧ CarriesOn (charts X.A X.F) (disks p.frame.space q) φ (-Λ) :=
  (polynomial (X.data hl).complete.2.1).trans ((X.data hl).kerr_local q x)

theorem five (hl : Λ < 0) : Null.Vacuum5 X.A Λ X.F := (X.data hl).five

end Input

#print axioms Input.pair_iff
#print axioms Input.metric_iff
#print axioms Input.section_iff
#print axioms Input.any_iff
#print axioms Input.patch_iff
#print axioms Input.kerr
#print axioms Input.five
end PC3461.Catalog
end
