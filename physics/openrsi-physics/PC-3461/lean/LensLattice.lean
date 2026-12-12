import LensTorus

/- Use the ordered collapsing generators as the basis of the angle plane.
   In turns the periods of the covering sphere are the integer pairs.
   A larger lattice must contain no fractional periods on either axis. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.LensLattice
open LensTorus

abbrev Plane := ℝ × ℝ

def reduce : Plane →+ Torus where
  toFun x := (↑x.1, ↑x.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjective : Function.Surjective reduce := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(u,v),rfl⟩

def periods : AddSubgroup Plane := reduce.ker

private theorem integer_iff (x : ℝ) : (↑x : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]

theorem periods_iff (x y : ℝ) : (x,y) ∈ periods ↔
    (∃ i : ℤ, (i : ℝ) = x) ∧ (∃ j : ℤ, (j : ℝ) = y) := by
  rw [← integer_iff, ← integer_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

/-- Neither collapsing vector admits a strictly smaller positive period. -/
def Primitive (Γ : AddSubgroup Plane) : Prop :=
  (∀ x : ℝ, (x,0) ∈ Γ → ∃ i : ℤ, (i : ℝ) = x) ∧
  (∀ y : ℝ, (0,y) ∈ Γ → ∃ j : ℤ, (j : ℝ) = y)

private theorem no_axis (H : AddSubgroup Torus) :
    Free H ↔ (∀ x : UnitAddCircle, (x,0) ∈ H → x = 0) ∧
      (∀ y : UnitAddCircle, (0,y) ∈ H → y = 0) := by
  rw [free_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro x hx
      have e : (⟨(x,0),hx⟩ : H) = 0 := h₂ rfl
      exact congrArg (first H) e
    · intro y hy
      have e : (⟨(0,y),hy⟩ : H) = 0 := h₁ rfl
      exact congrArg (second H) e
  · rintro ⟨h₁,h₂⟩
    constructor
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
      change x = x' at he
      subst x'
      have hm : (0,y-y') ∈ H := by simpa using H.sub_mem h h'
      exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp (h₂ _ hm)))
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
      change y = y' at he
      subst y'
      have hm : (x-x',0) ∈ H := by simpa using H.sub_mem h h'
      exact Subtype.ext (Prod.ext (sub_eq_zero.mp (h₁ _ hm)) rfl)

theorem primitive_preimage (H : AddSubgroup Torus) :
    Primitive (H.comap reduce) ↔ Free H := by
  rw [no_axis]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro x hx
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (integer_iff x).mpr (h₁ x hx)
    · intro y hy
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (integer_iff y).mpr (h₂ y hy)
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun x hx => (integer_iff x).mp (h₁ _ hx), fun y hy => (integer_iff y).mp (h₂ _ hy)⟩

/-- Recover the entire enlargement from its group of phases. -/
theorem recover {Γ : AddSubgroup Plane} (h : periods ≤ Γ) :
    (Γ.map reduce).comap reduce = Γ := AddSubgroup.comap_map_eq_self h

theorem primitive_iff {Γ : AddSubgroup Plane} (h : periods ≤ Γ) :
    Primitive Γ ↔ Free (Γ.map reduce) := by
  rw [← primitive_preimage, recover h]

theorem index (Γ : AddSubgroup Plane) : periods.relIndex Γ = Nat.card (Γ.map reduce) := by
  rw [periods, AddSubgroup.relIndex_ker]

variable {ℓ : ℕ} [NeZero ℓ]

def lattice (q : (ZMod ℓ)ˣ) : AddSubgroup Plane := (deck q).comap reduce

theorem lattice_formula (q : (ZMod ℓ)ˣ) :
    lattice q = periods ⊔ AddSubgroup.zmultiples
      ((1 / (ℓ : ℝ), ((q : ZMod ℓ).val : ℝ) / ℓ) : Plane) := by
  rw [lattice, cyclic]
  let v : Plane := (1 / (ℓ : ℝ), ((q : ZMod ℓ).val : ℝ) / ℓ)
  change (AddSubgroup.zmultiples (reduce v)).comap reduce = _
  rw [← AddMonoidHom.map_zmultiples, AddSubgroup.comap_map_eq, sup_comm]
  rfl

theorem map_lattice (q : (ZMod ℓ)ˣ) : (lattice q).map reduce = deck q :=
  AddSubgroup.map_comap_eq_self_of_surjective surjective _

theorem admissible (q : (ZMod ℓ)ˣ) :
    periods ≤ lattice q ∧ periods.relIndex (lattice q) = ℓ ∧ Primitive (lattice q) := by
  refine ⟨?_, ?_, (primitive_preimage _).mpr (deck_free q)⟩
  · rw [lattice_formula]
    exact le_sup_left
  · rw [index, map_lattice, LensTorus.order]

theorem identity_iff (q r : (ZMod ℓ)ˣ) : lattice q = lattice r ↔ r = q := by
  rw [lattice, lattice, (AddSubgroup.comap_injective surjective).eq_iff, LensTorus.identity_iff]

/-- No other finite-index enlargement with these primitive periods exists. -/
theorem classify {Γ : AddSubgroup Plane} (h : periods ≤ Γ) (hc : periods.relIndex Γ = ℓ) :
    Primitive Γ ↔ ∃! q : (ZMod ℓ)ˣ, Γ = lattice q := by
  constructor
  · intro hp
    rw [index] at hc
    obtain ⟨q,hq,_⟩ := (LensTorus.classify (Γ.map reduce) hc).mp ((primitive_iff h).mp hp)
    have e : Γ = lattice q := by rw [lattice, ← hq, recover h]
    exact ⟨q,e,fun r hr => (identity_iff q r).mp (e.symm.trans hr)⟩
  · rintro ⟨q,rfl,_⟩
    exact (admissible q).2.2

/-- The signed coordinate interchange on the angle plane descends to
the involution on the phase torus. -/
def flip : Plane →+ Plane where
  toFun u := (-u.2,-u.1)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

theorem flip_map (q : (ZMod ℓ)ˣ) : (lattice q).map flip = lattice q⁻¹ := by
  rw [lattice, lattice, ← LensTorus.flip_map]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨reduce y, hy, rfl⟩
  · rintro ⟨θ,hθ,hx⟩
    have e : reduce (flip x) = θ := by
      change LensTorus.flip (reduce x) = θ
      rw [← hx]
      simp [LensTorus.flip]
    refine ⟨flip x, ?_, by simp [flip]⟩
    change reduce (flip x) ∈ deck q
    rwa [e]

theorem flip_iff (q r : (ZMod ℓ)ˣ) : (lattice q).map flip = lattice r ↔ r = q⁻¹ := by
  rw [flip_map, identity_iff]

open Set

/-- A discrete enlargement has finite index over the covering periods.
Each coset has a representative in the compact unit square. -/
theorem finite_phases {Γ : AddSubgroup Plane} [DiscreteTopology Γ] (h : periods ≤ Γ) :
    Finite (Γ.map reduce) := by
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have dc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have gd : IsDiscrete (Γ : Set Plane) := ⟨inferInstance⟩
  have fin : (D ∩ (Γ : Set Plane)).Finite :=
    (dc.inter_right AddSubgroup.isClosed_of_discreteTopology).finite (gd.mono inter_subset_right)
  have rep (z : UnitAddCircle) : ∃ u ∈ Icc (0:ℝ) 1, (↑u : UnitAddCircle) = z := by
    let u := AddCircle.equivIco (1:ℝ) 0 z
    exact ⟨u.val, ⟨u.property.1, by simpa using u.property.2.le⟩, AddCircle.coe_equivIco⟩
  apply Set.finite_coe_iff.mpr
  apply (fin.image reduce).subset
  intro z hz
  obtain ⟨u,hu,eu⟩ := rep z.1
  obtain ⟨v,hv,ev⟩ := rep z.2
  have e : reduce (u,v) = z := Prod.ext eu ev
  refine ⟨(u,v), ⟨⟨hu,hv⟩,?_⟩, e⟩
  rw [← recover h]
  change reduce (u,v) ∈ Γ.map reduce
  rwa [e]

theorem finite_index {Γ : AddSubgroup Plane} [DiscreteTopology Γ] (h : periods ≤ Γ) :
    0 < periods.relIndex Γ := by
  have := finite_phases h
  rw [index]
  exact Nat.card_pos

theorem periods_discrete : DiscreteTopology periods := by
  let Z : Set ℝ := AddSubgroup.zmultiples (1 : ℝ)
  have eq : (periods : Set Plane) = Z ×ˢ Z := by
    ext ⟨x,y⟩
    change (x,y) ∈ periods ↔ x ∈ AddSubgroup.zmultiples (1:ℝ) ∧ y ∈ AddSubgroup.zmultiples (1:ℝ)
    rw [periods_iff]
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  have : DiscreteTopology Z := inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (1:ℝ)))
  rw [← SetLike.isDiscrete_iff_discreteTopology, eq, isDiscrete_iff_discreteTopology,
    (Homeomorph.Set.prod Z Z).discreteTopology_iff]
  infer_instance

theorem lattice_discrete (q : (ZMod ℓ)ˣ) : DiscreteTopology (lattice q) := by
  obtain ⟨h,hc,_⟩ := admissible q
  have : periods.IsFiniteRelIndex (lattice q) := ⟨by rw [hc]; exact NeZero.ne ℓ⟩
  exact (AddSubgroup.discreteTopology_iff_of_isFiniteRelIndex h).mp periods_discrete

/-- For a discrete enlargement, both the positive index and the complete
list of primitive lattices follow without assuming finiteness separately. -/
theorem classify_discrete {Γ : AddSubgroup Plane} [DiscreteTopology Γ] (h : periods ≤ Γ) :
    ∃ n : ℕ, 0 < n ∧ periods.relIndex Γ = n ∧
    (Primitive Γ ↔ ∃! q : (ZMod n)ˣ, Γ = periods ⊔ AddSubgroup.zmultiples
      ((1 / (n : ℝ), ((q : ZMod n).val : ℝ) / n) : Plane)) := by
  have hn := finite_index h
  have : NeZero (periods.relIndex Γ) := ⟨hn.ne'⟩
  refine ⟨_, hn, rfl, ?_⟩
  simpa only [lattice_formula] using (classify h rfl)

#print axioms classify_discrete
#print axioms surjective
#print axioms periods_iff
#print axioms primitive_preimage
#print axioms recover
#print axioms primitive_iff
#print axioms index
#print axioms lattice_formula
#print axioms map_lattice
#print axioms admissible
#print axioms identity_iff
#print axioms classify
#print axioms flip_map
#print axioms flip_iff
#print axioms finite_phases
#print axioms finite_index
#print axioms periods_discrete
#print axioms lattice_discrete
end PC3461.LensLattice
end
