import NullResult
import OriginalResolution
import CreatedInvariant

/- The horizon equation alone is equivalent to unique five-dimensional Gaussian-null completion. Constructions and recognition use the same vacuum law. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {π : W → H}

theorem Reduction.five (α : Reduction A Λ F) : Null.Vacuum5 A Λ F :=
  ⟨fun p _ h => α.equation.chart_smooth p h,fun _ _ h => α.signature h,
    fun _ _ h => α.einstein h⟩

theorem five_iff (hl : Λ < 0) (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    Null.Vacuum5 A Λ F ↔ Intrinsic.HorizonEquation A Λ ∧ F = Intrinsic.scalar A Λ := by
  rw [← Intrinsic.vacuum_iff]
  exact ⟨fun h => h.vacuum,fun h => (reduce hl h cov surj).some.five⟩

theorem five_exists (hl : Λ < 0) (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    Intrinsic.HorizonEquation A Λ ↔ ∃! F : H → ℝ, Null.Vacuum5 A Λ F := by
  constructor
  · intro h
    exact ⟨_,(five_iff hl cov surj).mpr ⟨h,rfl⟩,fun _ v => v.vacuum.unique⟩
  rintro ⟨_,v,_⟩
  exact ((five_iff hl cov surj).mp v).1

theorem solution (hl : Λ < 0) (v : Intrinsic.HorizonEquation A Λ)
    (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    Nonempty (Reduction A Λ (Intrinsic.scalar A Λ)) := reduce hl v.vacuum cov surj

theorem created (hl : Λ < 0) {M : Space} (f : Full M) (t : Twisted M)
    {n : ℕ} [NeZero n] (q : (ZMod n)ˣ) :
    Intrinsic.HorizonEquation (Created.atlas hl f t q) Λ ∧
    Created.potential Λ M q = Intrinsic.scalar (Created.atlas hl f t q) Λ :=
  Intrinsic.vacuum_iff.mp (Created.vacuum hl f t q)

#print axioms Reduction.five
#print axioms five_iff
#print axioms five_exists
#print axioms solution
#print axioms created
end PC3461.Original
end
