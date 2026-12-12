import NegativeLens

/- Signed actions on the lens groups of either sign of the cosmological
constant. The factor 2π/ℓ is suppressed in both coordinates. -/
set_option autoImplicit false
namespace PC3461.LensLabels
open NegativeLens

abbrev Torsion (ℓ : ℕ) := ZMod ℓ × ZMod ℓ

variable {ℓ : ℕ}

/-- Reverse a single circle. -/
def reflect : Torsion ℓ →+ Torsion ℓ where
  toFun p := (p.1,-p.2)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

theorem reflect_map (q : (ZMod ℓ)ˣ) : (graph q).map reflect = graph (-q) := by
  ext ⟨x,y⟩
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,hp,e⟩
    change v = u * (q : ZMod ℓ) at hp
    rw [← e]
    change -v = u * (↑(-q) : ZMod ℓ)
    rw [Units.val_neg, mul_neg, hp]
  · intro h
    change y = x * (↑(-q) : ZMod ℓ) at h
    refine ⟨(x,-y),?_,?_⟩
    · change -y = x * (q : ZMod ℓ)
      rw [h, Units.val_neg, mul_neg, neg_neg]
    · change (x,- -y) = (x,y)
      rw [neg_neg]

/-- Changing both signs has no effect on the image of any subgroup. -/
theorem both_signs (H : AddSubgroup (Torsion ℓ)) (A : Torsion ℓ →+ Torsion ℓ) :
    H.map (-A) = H.map A := by
  ext p
  rw [AddSubgroup.mem_map, AddSubgroup.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨-u,H.neg_mem hu,by simp⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨-u,H.neg_mem hu,by simp⟩

/-- Apply output signs after the possible exchange of axes. -/
private def signs : Bool → Bool → (Torsion ℓ →+ Torsion ℓ)
  | false, false => AddMonoidHom.id _
  | false, true => reflect
  | true, false => -reflect
  | true, true => -(AddMonoidHom.id _)

def action (swap left right : Bool) : Torsion ℓ →+ Torsion ℓ :=
  (signs left right).comp (if swap then -NegativeLens.flip else AddMonoidHom.id _)

theorem coordinates (swap left right : Bool) (x y : ZMod ℓ) :
    action swap left right (x,y) =
    (if left then -(if swap then y else x) else (if swap then y else x),
     if right then -(if swap then x else y) else (if swap then x else y)) := by
  cases swap <;> cases left <;> cases right <;>
    simp [action, signs, reflect, NegativeLens.flip]

theorem bijective (swap left right : Bool) :
    Function.Bijective (action (ℓ := ℓ) swap left right) := by
  let B := action (ℓ := ℓ) swap (if swap then right else left) (if swap then left else right)
  have l : Function.LeftInverse B (action swap left right) := by
    rintro ⟨x,y⟩
    cases swap <;> cases left <;> cases right <;> simp [B, coordinates]
  have r : Function.RightInverse B (action swap left right) := by
    rintro ⟨x,y⟩
    cases swap <;> cases left <;> cases right <;> simp [B, coordinates]
  exact ⟨l.injective,r.surjective⟩

private theorem signs_map (q : (ZMod ℓ)ˣ) (left right : Bool) :
    (graph q).map (signs left right) = graph (if left = right then q else -q) := by
  cases left <;> cases right <;> simp [signs, both_signs, reflect_map]

/-- All eight signed permutations. The four possible expressions for the
new label need not be distinct modulo ℓ. -/
theorem action_map (q : (ZMod ℓ)ˣ) (swap left right : Bool) :
    (graph q).map (action swap left right) =
      graph (if left = right then (if swap then q⁻¹ else q)
        else -(if swap then q⁻¹ else q)) := by
  unfold action
  rw [← AddSubgroup.map_map]
  cases swap <;> simp [both_signs, flip_map, signs_map]

/-- Only the images of the two primitive rods need to be specified. -/
def OnRods (A : Torsion ℓ →+ Torsion ℓ) (swap left right : Bool) : Prop :=
  A (1,0) = action swap left right (1,0) ∧ A (0,1) = action swap left right (0,1)

theorem determined {A : Torsion ℓ →+ Torsion ℓ} {swap left right : Bool}
    (h : OnRods A swap left right) : A = action swap left right := by
  apply AddMonoidHom.ext
  rintro ⟨x,y⟩
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective x
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective y
  have e : (x,y) = m • ((1,0) : Torsion ℓ) + n • ((0,1) : Torsion ℓ) := by
    simp [Prod.smul_mk, zsmul_eq_mul, hm, hn]
  rw [e, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h.1, h.2]

theorem signed_iff {A : Torsion ℓ →+ Torsion ℓ} {swap left right : Bool}
    (h : OnRods A swap left right) (q r : (ZMod ℓ)ˣ) :
    (graph q).map A = graph r ↔
      r = if left = right then (if swap then q⁻¹ else q)
          else -(if swap then q⁻¹ else q) := by
  rw [determined h, action_map, identity_iff]

/-- Input from the geometry. For nonzero twist the two rod signs are
both tied to reversal of the interval. At zero twist the rod of the
nonrotating circle may change sign independently. The flag freeFirst
locates that circle in the target, so both endpoint conventions work. -/
def Allowed (K : ℝ) (swap freeFirst : Bool) (A : Torsion ℓ →+ Torsion ℓ) : Prop :=
  (K ≠ 0 ∧ OnRods A swap swap swap) ∨
  (K = 0 ∧ ∃ sign : Bool, OnRods A swap
    (if freeFirst then sign else false) (if freeFirst then false else sign))

/-- Exact label test for all four cases (twist zero or nonzero, profile
reflected or preserved). The interval comparison fixes swap *before*
testing the label. This statement applies also to orders one and two. -/
theorem classification (K : ℝ) (swap freeFirst : Bool) (q r : (ZMod ℓ)ˣ) :
    (∃ A, Allowed K swap freeFirst A ∧ (graph q).map A = graph r) ↔
    r = (if swap then q⁻¹ else q) ∨
      (K = 0 ∧ r = -(if swap then q⁻¹ else q)) := by
  constructor
  · rintro ⟨A, (⟨_,h⟩ | ⟨hk,s,h⟩), e⟩
    · left
      simpa using (signed_iff h q r).mp e
    · have v := (signed_iff h q r).mp e
      cases s
      · left
        simpa using v
      · right
        exact ⟨hk,by cases freeFirst <;> simpa using v⟩
  · rintro (e | ⟨hk,e⟩)
    · by_cases hk : K = 0
      · refine ⟨action swap false false, Or.inr ⟨hk, false, ?_⟩, ?_⟩
        · simp [OnRods]
        · rw [action_map, identity_iff]
          simpa using e
      · refine ⟨action swap swap swap, Or.inl ⟨hk, rfl, rfl⟩, ?_⟩
        rw [action_map, identity_iff]
        simpa using e
    · refine ⟨action swap freeFirst (!freeFirst), Or.inr ⟨hk, true, ?_⟩, ?_⟩
      · cases freeFirst <;> exact ⟨rfl,rfl⟩
      · rw [action_map, identity_iff]
        cases freeFirst <;> simpa using e

#print axioms reflect_map
#print axioms both_signs
#print axioms coordinates
#print axioms bijective
#print axioms action_map
#print axioms determined
#print axioms signed_iff
#print axioms classification
end PC3461.LensLabels
