import NegativeLens

/- Work with the actual angle circles ℝ/ℤ, whose periods are measured in turns.
   On the unit sphere in ℂ² the two axes test the two projections separately. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.LensTorus

abbrev Torus := UnitAddCircle × UnitAddCircle

def Sphere : Set (ℂ × ℂ) := {z | ‖z.1‖^2 + ‖z.2‖^2 = 1}

def rotate (θ : Torus) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((θ.1.toCircle : ℂ) * z.1, (θ.2.toCircle : ℂ) * z.2)

theorem rotate_zero (z : ℂ × ℂ) : rotate 0 z = z := by simp [rotate]

theorem rotate_add (θ φ : Torus) (z : ℂ × ℂ) :
    rotate (θ + φ) z = rotate θ (rotate φ z) := by
  simp [rotate, AddCircle.toCircle_add, mul_assoc]

theorem rotate_mem (θ : Torus) {z : ℂ × ℂ} (hz : z ∈ Sphere) : rotate θ z ∈ Sphere := by
  simpa only [Sphere, Set.mem_ofPred_eq, rotate, norm_mul, Circle.norm_coe, one_mul] using hz

def first (H : AddSubgroup Torus) (θ : H) := θ.val.1
def second (H : AddSubgroup Torus) (θ : H) := θ.val.2

/-- Each point of the sphere has an injective orbit map. -/
def Free (H : AddSubgroup Torus) : Prop :=
  ∀ z ∈ Sphere, Function.Injective (fun θ : H => rotate θ.val z)

/-- Freeness is equivalent to absence of a nontrivial kernel in either circle. -/
theorem free_iff (H : AddSubgroup Torus) :
    Free H ↔ Function.Injective (first H) ∧ Function.Injective (second H) := by
  constructor
  · intro h
    constructor
    · intro θ φ he
      apply h (1,0) (by simp [Sphere])
      simp [rotate, show θ.val.1 = φ.val.1 from he]
    · intro θ φ he
      apply h (0,1) (by simp [Sphere])
      simp [rotate, show θ.val.2 = φ.val.2 from he]
  · rintro ⟨h₁,h₂⟩ z hz θ φ he
    have inj := AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
    by_cases e : z.1 = 0
    · have e' : z.2 ≠ 0 := by
        intro e'
        simp [Sphere, e, e'] at hz
      exact h₂ (inj (Circle.coe_injective (mul_right_cancel₀ e' (congrArg Prod.snd he))))
    · exact h₁ (inj (Circle.coe_injective (mul_right_cancel₀ e (congrArg Prod.fst he))))

variable {ℓ : ℕ} [NeZero ℓ]

/-- The two coordinates of an ℓ-torsion point are measured in units of 1/ℓ. -/
def torsion (ℓ : ℕ) [NeZero ℓ] : (ZMod ℓ × ZMod ℓ) →+ Torus where
  toFun x := (ZMod.toAddCircle x.1, ZMod.toAddCircle x.2)
  map_zero' := by simp
  map_add' := by intros; simp

theorem torsion_injective (ℓ : ℕ) [NeZero ℓ] : Function.Injective (torsion ℓ) := by
  intro x y h
  exact Prod.ext (ZMod.toAddCircle_injective ℓ (congrArg Prod.fst h))
    (ZMod.toAddCircle_injective ℓ (congrArg Prod.snd h))

/-- The order of any finite subgroup kills all of its elements. -/
theorem in_torsion (H : AddSubgroup Torus) (hc : Nat.card H = ℓ) :
    H ≤ (torsion ℓ).range := by
  intro θ hθ
  have e : ℓ • θ = 0 := by
    rw [← hc]
    exact congrArg (fun t : H => (t : Torus)) (card_nsmul_eq_zero' (x := (⟨θ,hθ⟩ : H)))
  obtain ⟨i,_,hi⟩ := (AddCircle.nsmul_eq_zero_iff (u := θ.1) (NeZero.pos ℓ)).mp
    (congrArg Prod.fst e)
  obtain ⟨j,_,hj⟩ := (AddCircle.nsmul_eq_zero_iff (u := θ.2) (NeZero.pos ℓ)).mp
    (congrArg Prod.snd e)
  refine ⟨(i,j), Prod.ext ?_ ?_⟩
  · change ZMod.toAddCircle (i : ZMod ℓ) = θ.1
    simpa only [ZMod.toAddCircle_natCast, mul_one] using hi
  · change ZMod.toAddCircle (j : ZMod ℓ) = θ.2
    simpa only [ZMod.toAddCircle_natCast, mul_one] using hj

def deck (q : (ZMod ℓ)ˣ) : AddSubgroup Torus := (NegativeLens.graph q).map (torsion ℓ)

theorem order (q : (ZMod ℓ)ˣ) : Nat.card (deck q) = ℓ := by
  have e := (NegativeLens.graph q).equivMapOfInjective (torsion ℓ) (torsion_injective ℓ)
  exact (Nat.card_congr e.toEquiv).symm.trans (NegativeLens.order q)

theorem deck_free (q : (ZMod ℓ)ˣ) : Free (deck q) := by
  have h := NegativeLens.projections q
  rw [free_iff]
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    have e : (⟨u,hu⟩ : NegativeLens.graph q) = ⟨v,hv⟩ :=
      h.1.1 (ZMod.toAddCircle_injective ℓ he)
    exact Subtype.ext (congrArg (torsion ℓ) (congrArg Subtype.val e))
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    have e : (⟨u,hu⟩ : NegativeLens.graph q) = ⟨v,hv⟩ :=
      h.2.1 (ZMod.toAddCircle_injective ℓ he)
    exact Subtype.ext (congrArg (torsion ℓ) (congrArg Subtype.val e))

theorem identity_iff (q r : (ZMod ℓ)ˣ) : deck q = deck r ↔ r = q := by
  rw [deck, deck, (AddSubgroup.map_injective (torsion_injective ℓ)).eq_iff,
    NegativeLens.identity_iff]

/-- All free subgroups of the phase torus of the given order, including ℓ=1. -/
theorem classify (H : AddSubgroup Torus) (hc : Nat.card H = ℓ) :
    Free H ↔ ∃! q : (ZMod ℓ)ˣ, H = deck q := by
  constructor
  · intro hf
    obtain ⟨h₁,h₂⟩ := (free_iff H).mp hf
    let L := H.comap (torsion ℓ)
    have eq : L.map (torsion ℓ) = H := AddSubgroup.map_comap_eq_self (in_torsion H hc)
    have card : Nat.card L = ℓ := by
      rw [Nat.card_congr (L.equivMapOfInjective (torsion ℓ) (torsion_injective ℓ)).toEquiv, eq, hc]
    let lift := fun z : L => (⟨torsion ℓ z.val,z.property⟩ : H)
    have inj : Function.Injective lift :=
      fun _ _ h => Subtype.ext (torsion_injective ℓ (congrArg Subtype.val h))
    have hi : Function.Injective (NegativeLens.first L) := by
      intro x y h
      exact inj (h₁ (congrArg ZMod.toAddCircle h))
    have hj : Function.Injective (NegativeLens.second L) := by
      intro x y h
      exact inj (h₂ (congrArg ZMod.toAddCircle h))
    obtain ⟨q,hq,_⟩ := NegativeLens.classify L card hi hj
    have e : H = deck q := by rw [deck, ← hq, eq]
    exact ⟨q,e,fun r hr => (identity_iff q r).mp (e.symm.trans hr)⟩
  · rintro ⟨q,rfl,_⟩
    exact deck_free q

/-- In turns the ordered generator is (1/ℓ, q/ℓ). -/
theorem cyclic (q : (ZMod ℓ)ˣ) :
    deck q = AddSubgroup.zmultiples
      ((↑(1 / (ℓ : ℝ)), ↑(((q : ZMod ℓ).val : ℝ) / ℓ)) : Torus) := by
  rw [deck, NegativeLens.cyclic, AddMonoidHom.map_zmultiples]
  have h : ZMod.toAddCircle (1 : ZMod ℓ) = ↑(1 / (ℓ : ℝ)) := by
    simpa only [Nat.cast_one] using ZMod.toAddCircle_natCast (N := ℓ) 1
  congr 1
  exact Prod.ext h (ZMod.toAddCircle_apply _)

/-- Interchange of the axes with simultaneous negation of the angles. -/
def flip : Torus →+ Torus where
  toFun θ := (-θ.2, -θ.1)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

theorem flip_map (q : (ZMod ℓ)ˣ) : (deck q).map flip = deck q⁻¹ := by
  have comm : flip.comp (torsion ℓ) = (torsion ℓ).comp NegativeLens.flip := by
    ext x <;> simp [flip, torsion, NegativeLens.flip]
  rw [deck, AddSubgroup.map_map, comm, ← AddSubgroup.map_map, NegativeLens.flip_map, deck]

theorem flip_iff (q r : (ZMod ℓ)ˣ) : (deck q).map flip = deck r ↔ r = q⁻¹ := by
  rw [flip_map, identity_iff]

open scoped ComplexConjugate

def reflect (z : ℂ × ℂ) := (conj z.2, conj z.1)

theorem reflect_mem {z : ℂ × ℂ} (hz : z ∈ Sphere) : reflect z ∈ Sphere := by
  simpa only [Sphere, Set.mem_ofPred_eq, reflect, Complex.norm_conj, add_comm] using hz

theorem reflect_involutive : Function.Involutive reflect := by
  intro z
  simp [reflect]

theorem reflect_rotate (θ : Torus) (z : ℂ × ℂ) :
    reflect (rotate θ z) = rotate (flip θ) (reflect z) := by
  change (conj ((θ.2.toCircle : ℂ) * z.2), conj ((θ.1.toCircle : ℂ) * z.1)) =
    (((-θ.2).toCircle : ℂ) * conj z.2, ((-θ.1).toCircle : ℂ) * conj z.1)
  simp only [map_mul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

#print axioms rotate_zero
#print axioms rotate_add
#print axioms rotate_mem
#print axioms free_iff
#print axioms torsion_injective
#print axioms in_torsion
#print axioms order
#print axioms deck_free
#print axioms identity_iff
#print axioms classify
#print axioms cyclic
#print axioms flip_map
#print axioms flip_iff
#print axioms reflect_mem
#print axioms reflect_involutive
#print axioms reflect_rotate
end PC3461.LensTorus
end
