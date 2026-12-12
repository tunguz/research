import LensMaps
import LensSingle
import LensBoost
import LensInterval
import LensHomogeneous

/- For a given angular isometry, decide exactly when it carries one
period lattice onto the other. Lattices are in turns, so a common
factor 2π has been omitted. See LENS_SPACES.md for the geometric steps. -/
open BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.Lens
open LensAxes LensRods LensLattice

variable {d e : OrbitData} {u v p w : V} {F : V ≃ₗ[ℝ] V} {swap : Bool}
variable {ℓ : ℕ} [NeZero ℓ]

def basis (u v : V) : Plane →+ V where
  toFun x := x.1 • u + x.2 • v
  map_zero' := by simp
  map_add' x y := by simp [add_smul]; abel

def periodGroup (q : (ZMod ℓ)ˣ) (u v : V) : AddSubgroup V :=
  (lattice q).map (basis u v)

theorem independent (h : RegularSphericalData (-1) 1 d)
    (hu : RegularAxis (-1) 1 (-1) d u) (hv : RegularAxis (-1) 1 1 d v) :
    area u v ≠ 0 := by
  obtain ⟨a,b,ha,hb,hn⟩ := h.independent_axes
  change area a b ≠ 0 at hn
  rcases LensAxes.unique h (by norm_num) hu ha with rfl|rfl <;>
    rcases LensAxes.unique h (by norm_num) hv hb with rfl|rfl <;>
    unfold area at * <;> (try simp only [Pi.neg_apply]) <;>
    intro he <;> apply hn <;> linarith

private theorem inj (h : area p w ≠ 0) : Function.Injective (basis p w) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  have f := congrFun eq 0
  have g := congrFun eq 1
  simp [basis] at f g
  apply Prod.ext
  · change x = a
    apply mul_right_cancel₀ h
    unfold area
    linear_combination w 1*f - w 0*g
  · change y = b
    apply mul_right_cancel₀ h
    unfold area
    linear_combination -(p 1)*f + p 0*g

private theorem matching (h : area p w ≠ 0) (q r : (ZMod ℓ)ˣ) (L : Plane →+ Plane)
    (eq : ∀ x : Plane, F (basis u v x) = basis p w (L x)) :
    (periodGroup q u v).map F.toLinearMap.toAddMonoidHom = periodGroup r p w ↔
      (lattice q).map L = lattice r := by
  have hh : F.toLinearMap.toAddMonoidHom.comp (basis u v) = (basis p w).comp L :=
    AddMonoidHom.ext eq
  rw [periodGroup, periodGroup, AddSubgroup.map_map, hh, ← AddSubgroup.map_map,
    (AddSubgroup.map_injective (inj h)).eq_iff]

/-- For nonzero twist, the label is inverted exactly with the profile.
Both regular axes and the angular field comparison enter the proof. -/
theorem twisting_iff (m : Match d e swap F) (h : RegularSphericalData (-1) 1 e)
    (src : Twisting d u v) (dst : Twisting e p w) (q r : (ZMod ℓ)ˣ) :
    (periodGroup q u v).map F.toLinearMap.toAddMonoidHom = periodGroup r p w ↔
      r = if swap then q⁻¹ else q := by
  obtain ⟨hu,hv⟩ := twisting m h src dst
  cases swap
  · refine (matching dst.det.ne' q r (AddMonoidHom.id _) ?_).trans ?_
    · intro a
      simp [basis,hu,hv]
    · simpa using identity_iff q r
  · refine (matching dst.det.ne' q r LensLattice.flip ?_).trans (flip_iff q r)
    intro a
    simp [basis,hu,hv,LensLattice.flip,add_comm]

/-- With the single rotating end last, changing the sign of the first
generator is exactly the additional label operation q ↦ −q. -/
theorem single_iff (m : Match d e false F) (h : RegularSphericalData (-1) 1 e)
    (src : Single d u v) (dst : Single e p w) (q r : (ZMod ℓ)ˣ) :
    (periodGroup q u v).map F.toLinearMap.toAddMonoidHom = periodGroup r p w ↔
      (F u = p ∧ r = q) ∨ (F u = -p ∧ r = -q) := by
  have hdet := independent h dst.left dst.right
  have ne : p ≠ -p := by
    intro hz
    have hp (i : Fin 2) : p i = 0 := by
      have z := congrFun hz i
      rw [Pi.neg_apply] at z
      linarith
    exact hdet (by simp [area,hp])
  obtain ⟨h1,h2⟩ := single m h src dst
  rcases h1 with eq|eq
  · refine (matching hdet q r (AddMonoidHom.id _) ?_).trans ?_
    · intro a
      simp [basis,eq,h2]
    · simp [eq,ne,identity_iff]
  · refine (matching hdet q r LensSingle.mirror ?_).trans ?_
    · intro a
      simp [basis,eq,h2,LensSingle.mirror]
    · simp [eq,Ne.symm ne,LensSingle.lattice_iff]

/-- In a diagonal single-spin representative both possibilities are realized
on the same orbit fields. The left generator is the nonrotating one. -/
theorem single_labels (h : RegularSphericalData (-1) 1 d) (src : Single d u v)
    (hp : 0 < d.g11 (-1)) (hy : ∀ x ∈ Set.Icc (-1:ℝ) 1, d.g12 x = 0)
    (q r : (ZMod ℓ)ˣ) :
    (∃ F : V ≃ₗ[ℝ] V, Match d d false F ∧
      (periodGroup q u v).map F.toLinearMap.toAddMonoidHom = periodGroup r u v) ↔
      r = q ∨ r = -q := by
  constructor
  · rintro ⟨F,m,eq⟩
    exact ((single_iff m h src src q r).mp eq).imp And.right And.right
  · rintro (he|he)
    · have m : Match d d false (LinearEquiv.refl ℝ V) :=
        ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,rfl⟩
      exact ⟨_,m,(single_iff m h src src q r).mpr (Or.inl ⟨rfl,he⟩)⟩
    · obtain ⟨m,hu,_⟩ := LensMaps.single src hp hy
      exact ⟨_,m,(single_iff m h src src q r).mpr (Or.inr ⟨hu,he⟩)⟩

/-- When the normalized profiles are reflected, there is an angular
identification of the fields and periods precisely for the inverse label. -/
theorem reversed_labels (h : RegularSphericalData (-1) 1 e)
    (src : Twisting d u v) (dst : Twisting e p w)
    (hp : ∀ x ∈ Set.Icc (-1:ℝ) 1, d.g11 x = e.g11 (-x))
    (hy : ∀ x ∈ Set.Icc (-1:ℝ) 1, d.g12 x = -e.g12 (-x))
    (hz : ∀ x ∈ Set.Icc (-1:ℝ) 1, d.g22 x = e.g22 (-x)) (q r : (ZMod ℓ)ˣ) :
    (∃ F : V ≃ₗ[ℝ] V, Match d e true F ∧
      (periodGroup q u v).map F.toLinearMap.toAddMonoidHom = periodGroup r p w) ↔
      r = q⁻¹ := by
  constructor
  · rintro ⟨F,m,eq⟩
    exact (twisting_iff m h src dst q r).mp eq
  · intro hr
    have m := LensMaps.reversed (d := d) (e := e) (swap := true) hp hy hz
    exact ⟨_,m,(twisting_iff m h src dst q r).mpr hr⟩

#check LensLattice.classify_discrete
#check LensTorus.classify
#check LensBoost.vertical_iff
#check LensInterval.rigidity
#check LensHomogeneous.conjugate_iff
#check twisting_iff
#check single_iff
#check single_labels
#check reversed_labels
#print axioms single_labels
#print axioms reversed_labels
#print axioms independent
#print axioms twisting_iff
#print axioms single_iff
end PC3461.Lens
end
