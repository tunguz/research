import LensLattice
import LensLabels

/- A single free sign at zero twist. Reverse the first coordinate in the
ordered rod basis, descend through ℝ²/ℤ², and conjugate z₁ on the sphere. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.LensSingle
open LensLattice LensTorus
open scoped ComplexConjugate

def mirror : Plane →+ Plane where
  toFun x := (-x.1,x.2)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

theorem mirror_involutive : Function.Involutive mirror := by
  intro x
  simp [mirror]

def linear : Plane ≃ₗ[ℝ] Plane where
  toFun := mirror
  invFun := mirror
  map_add' := map_add mirror
  map_smul' := by intros; simp [mirror]
  left_inv := mirror_involutive
  right_inv := mirror_involutive

theorem linear_apply (x y : ℝ) : linear (x,y) = (-x,y) := rfl

def phase : Torus →+ Torus where
  toFun x := (-x.1,x.2)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

theorem phase_involutive : Function.Involutive phase := by
  intro x
  simp [phase]

theorem reduce_mirror (x : Plane) : reduce (mirror x) = phase (reduce x) := rfl

variable {ℓ : ℕ} [NeZero ℓ]

theorem deck_map (q : (ZMod ℓ)ˣ) : (deck q).map phase = deck (-q) := by
  have comm : phase.comp (torsion ℓ) = (torsion ℓ).comp (-LensLabels.reflect) := by
    ext x <;> simp [phase, torsion, LensLabels.reflect]
  rw [LensTorus.deck, AddSubgroup.map_map, comm, ← AddSubgroup.map_map,
    LensLabels.both_signs, LensLabels.reflect_map, LensTorus.deck]

theorem deck_iff (q r : (ZMod ℓ)ˣ) : (deck q).map phase = deck r ↔ r = -q := by
  rw [deck_map, LensTorus.identity_iff]

/-- Equality of the full real period lattices, with the covering periods
included. The proof works even when the quotient label equals its negative. -/
theorem lattice_map (q : (ZMod ℓ)ˣ) : (lattice q).map mirror = lattice (-q) := by
  rw [lattice, lattice, ← deck_map]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨reduce y,hy,(reduce_mirror y).symm⟩
  · rintro ⟨θ,hθ,he⟩
    refine ⟨mirror x,?_,mirror_involutive x⟩
    change reduce (mirror x) ∈ deck q
    rwa [reduce_mirror, ← he, phase_involutive θ]

theorem lattice_iff (q r : (ZMod ℓ)ˣ) : (lattice q).map mirror = lattice r ↔ r = -q := by
  rw [lattice_map, LensLattice.identity_iff]

theorem swapped_iff (q r : (ZMod ℓ)ˣ) :
    (lattice q).map (mirror.comp LensLattice.flip) = lattice r ↔ r = -q⁻¹ := by
  rw [← AddSubgroup.map_map, LensLattice.flip_map, lattice_iff]

def conjugate (z : ℂ × ℂ) : ℂ × ℂ := (conj z.1,z.2)

theorem conjugate_mem {z : ℂ × ℂ} (hz : z ∈ Sphere) : conjugate z ∈ Sphere := by
  simpa only [Sphere, Set.mem_ofPred_eq, conjugate, Complex.norm_conj] using hz

theorem conjugate_involutive : Function.Involutive conjugate := by
  intro z
  simp [conjugate]

theorem conjugate_rotate (θ : Torus) (z : ℂ × ℂ) :
    conjugate (rotate θ z) = rotate (phase θ) (conjugate z) := by
  change (conj ((θ.1.toCircle : ℂ) * z.1), (θ.2.toCircle : ℂ) * z.2) =
    (((-θ.1).toCircle : ℂ) * conj z.1, (θ.2.toCircle : ℂ) * z.2)
  simp only [map_mul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- The two points represent the same class for q exactly when their
conjugates represent the same class for -q. -/
theorem orbit_iff (q : (ZMod ℓ)ˣ) (z w : ℂ × ℂ) :
    (∃ θ ∈ deck q, rotate θ z = w) ↔
      ∃ φ ∈ deck (-q), rotate φ (conjugate z) = conjugate w := by
  rw [← deck_map]
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    exact ⟨phase θ,⟨θ,hθ,rfl⟩,(conjugate_rotate θ z).symm⟩
  · rintro ⟨_,⟨θ,hθ,rfl⟩,e⟩
    exact ⟨θ,hθ,conjugate_involutive.injective ((conjugate_rotate θ z).trans e)⟩

#print axioms mirror_involutive
#print axioms linear_apply
#print axioms phase_involutive
#print axioms reduce_mirror
#print axioms deck_map
#print axioms deck_iff
#print axioms lattice_map
#print axioms lattice_iff
#print axioms swapped_iff
#print axioms conjugate_mem
#print axioms conjugate_involutive
#print axioms conjugate_rotate
#print axioms orbit_iff
end PC3461.LensSingle
end
