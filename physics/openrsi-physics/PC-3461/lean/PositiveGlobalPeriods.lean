import PositiveGlobalDescent
import LensClassification

/-! Exact action on the period lattice of the angular comparison.
Signs here refer to the actual chosen primitive generators. -/
open BiaxialHorizon
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace PC3461.PositiveGlobal
open LensAxes LensRods Lens LensLattice
variable {ℓ : ℕ} [NeZero ℓ]
variable {d e : OrbitData} {v w p t : V} {L : V ≃ₗ[ℝ] V}

private theorem injective_basis (h : area p t ≠ 0) : Function.Injective (basis p t) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  have f := congrFun eq 0
  have g := congrFun eq 1
  simp [basis] at f g
  apply Prod.ext
  · change x = a
    apply mul_right_cancel₀ h
    unfold area
    linear_combination t 1*f - t 0*g
  · change y = b
    apply mul_right_cancel₀ h
    unfold area
    linear_combination -(p 1)*f + p 0*g

private theorem match_lattice (h : area p t ≠ 0) (q j : (ZMod ℓ)ˣ) (T : Plane →+ Plane)
    (eq : ∀ z : Plane, L (basis v w z) = basis p t (T z)) :
    (periodGroup q v w).map L.toLinearMap.toAddMonoidHom = periodGroup j p t ↔
      (lattice q).map T = lattice j := by
  have hh : L.toLinearMap.toAddMonoidHom.comp (basis v w) = (basis p t).comp T :=
    AddMonoidHom.ext eq
  rw [periodGroup, periodGroup, AddSubgroup.map_map, hh, ← AddSubgroup.map_map,
    (AddSubgroup.map_injective (injective_basis h)).eq_iff]

private theorem neg_map (D : AddSubgroup Plane) (T : Plane →+ Plane) :
    D.map (-T) = D.map T := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨-z,D.neg_mem hz,by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨-z,D.neg_mem hz,by simp⟩

def parityLabel (q : (ZMod ℓ)ˣ) (reverse opposite : Bool) : (ZMod ℓ)ˣ :=
  let j := if reverse then q⁻¹ else q
  if opposite then -j else j

/-- Reversing both primitive generators has no effect. A relative
sign negates the label, and exchanging the axes inverts it. -/
theorem period_test (h : area p t ≠ 0) (q j : (ZMod ℓ)ˣ) (swap s₁ s₂ : Bool)
    (hv : L v = (if s₁ then -(if swap then t else p) else (if swap then t else p)))
    (hw : L w = (if s₂ then -(if swap then p else t) else (if swap then p else t))) :
    (periodGroup q v w).map L.toLinearMap.toAddMonoidHom = periodGroup j p t ↔
    j = parityLabel q swap (xor s₁ s₂) := by
  cases swap <;> cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv hw
  · refine (match_lattice h q j (AddMonoidHom.id _) ?_).trans ?_
    · intro z; simp [basis,hv,hw]
    simpa [parityLabel] using identity_iff q j
  · refine (match_lattice h q j (-LensSingle.mirror) ?_).trans ?_
    · intro z; simp [basis,hv,hw,LensSingle.mirror]
    rw [neg_map]; exact LensSingle.lattice_iff q j
  · refine (match_lattice h q j LensSingle.mirror ?_).trans (LensSingle.lattice_iff q j)
    intro z; simp [basis,hv,hw,LensSingle.mirror]
  · refine (match_lattice h q j (-(AddMonoidHom.id _)) ?_).trans ?_
    · intro z; simp [basis,hv,hw]
    rw [neg_map]; simpa [parityLabel] using identity_iff q j
  · refine (match_lattice h q j (-LensLattice.flip) ?_).trans ?_
    · intro z; simp [basis,hv,hw,LensLattice.flip,add_comm]
    rw [neg_map]; exact flip_iff q j
  · refine (match_lattice h q j (-(LensSingle.mirror.comp LensLattice.flip)) ?_).trans ?_
    · intro z; simp [basis,hv,hw,LensSingle.mirror,LensLattice.flip,add_comm]
    rw [neg_map]; exact LensSingle.swapped_iff q j
  · refine (match_lattice h q j (LensSingle.mirror.comp LensLattice.flip) ?_).trans
      (LensSingle.swapped_iff q j)
    intro z; simp [basis,hv,hw,LensSingle.mirror,LensLattice.flip,add_comm]
  · refine (match_lattice h q j LensLattice.flip ?_).trans (flip_iff q j)
    intro z; simp [basis,hv,hw,LensLattice.flip,add_comm]

#print axioms period_test


/-- A single comparison on the universal angular planes for equal
continuous parameters. For every quotient order and both labels it
decides exactly whether this map descends on the regular cylinder. -/
theorem quotient_comparison {Λ m a c n b k : ℝ}
    (rd : RegularSphericalData (-1) 1 d) (re : RegularSphericalData (-1) 1 e)
    (Q : Positive.Profile Λ m a c d) (W : Positive.Profile Λ n b k e)
    (hs : |a|/m = |b|/n) (ht : c/m = k/n)
    (vl : RegularAxis (-1) 1 (-1) d v) (wr : RegularAxis (-1) 1 1 d w)
    (pl : RegularAxis (-1) 1 (-1) e p) (tr : RegularAxis (-1) 1 1 e t) :
    ∃ (swap s₁ s₂ : Bool) (F : Point →L[ℝ] Point) (L : V ≃ₗ[ℝ] V),
      Function.Bijective F ∧ (∀ y, (F y).1 = orient swap y.1) ∧
      (∀ z, F (liftV z) = liftV (L z)) ∧
      (∀ x ∈ Set.Ioo (-1:ℝ) 1, ∀ (R dv dR : ℝ) (z : Point),
        normalized e k (orient swap x) R dv dR (F z) = normalized d c x R dv dR z) ∧
      L v = (if s₁ then -(if swap then t else p) else (if swap then t else p)) ∧
      L w = (if s₂ then -(if swap then p else t) else (if swap then p else t)) ∧
      ∀ (N : ℕ) [NeZero N] (q j : (ZMod N)ˣ),
        (periodGroup q v w).map L.toLinearMap.toAddMonoidHom = periodGroup j p t ↔
          j = parityLabel q swap (xor s₁ s₂) := by
  obtain ⟨u,F,A,hu,bij,hf,ha,hmet,rod⟩ := geometric_comparison rd re Q W hs ht
  obtain ⟨sw,hoe⟩ : ∃ sw : Bool, ∀ y, u*y = orient sw y := by
    rcases sq_eq_one_iff.mp hu with h|h
    · exact ⟨false,fun y => by simp [orient,h]⟩
    exact ⟨true,fun y => by simp [orient,h]⟩
  have left : RegularAxis (-1) 1 (u*(-1)) e (if sw then t else p) := by
    rw [hoe]
    cases sw
    · exact pl
    simpa [orient] using tr
  have right : RegularAxis (-1) 1 (u*1) e (if sw then p else t) := by
    rw [hoe]
    cases sw
    · exact tr
    exact pl
  have signs (z y : V) (h : z = y ∨ z = -y) : ∃ s : Bool, z = if s then -y else y := by
    rcases h with H|H
    · exact ⟨false,H⟩
    exact ⟨true,H⟩
  obtain ⟨s₁,hv⟩ := signs _ _ (rod (-1) (by norm_num) v _ vl left)
  obtain ⟨s₂,hw⟩ := signs _ _ (rod 1 (by norm_num) w _ wr right)
  refine ⟨sw,s₁,s₂,F,A,bij,fun y => (hf y).trans (hoe _),ha,?_,hv,hw,?_⟩
  · intro x hx
    rw [← hoe]
    exact hmet x hx
  intro N inst q j
  exact period_test (Lens.independent re pl tr) q j sw s₁ s₂ hv hw

#print axioms quotient_comparison
end PC3461.PositiveGlobal
end
