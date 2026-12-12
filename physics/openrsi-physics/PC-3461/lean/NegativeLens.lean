import Comparison

/- Lens labels in the ℓ-torsion of the two angle circles, written in
units of 2π/ℓ. We fix ℓ, the order of the subgroup. -/
set_option autoImplicit false
namespace PC3461.NegativeLens

variable {ℓ : ℕ}

def graph (q : (ZMod ℓ)ˣ) : AddSubgroup (ZMod ℓ × ZMod ℓ) where
  carrier := {p | p.2 = p.1 * (q : ZMod ℓ)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 = x.1 * (q : ZMod ℓ) at hx
    change y.2 = y.1 * (q : ZMod ℓ) at hy
    simp [hx, hy, add_mul]
  neg_mem' := by
    intro x hx
    change x.2 = x.1 * (q : ZMod ℓ) at hx
    simp [hx]

theorem cyclic (q : (ZMod ℓ)ˣ) :
    graph q = AddSubgroup.zmultiples ((1, (q : ZMod ℓ)) : ZMod ℓ × ZMod ℓ) := by
  ext ⟨x,y⟩
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    change y = x * (q : ZMod ℓ) at h
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
    exact ⟨n, by simp [Prod.smul_mk, zsmul_eq_mul, hn, h]⟩
  · rintro ⟨n, eq⟩
    rw [← eq]
    exact (graph q).zsmul_mem (show ((1, (q : ZMod ℓ)) : ZMod ℓ × ZMod ℓ) ∈ graph q from
      (one_mul (q : ZMod ℓ)).symm) n

def first (H : AddSubgroup (ZMod ℓ × ZMod ℓ)) (p : H) : ZMod ℓ := p.val.1
def second (H : AddSubgroup (ZMod ℓ × ZMod ℓ)) (p : H) : ZMod ℓ := p.val.2

theorem projections (q : (ZMod ℓ)ˣ) :
    Function.Bijective (first (graph q)) ∧ Function.Bijective (second (graph q)) := by
  have eq (p : graph q) : second _ p = first _ p * (q : ZMod ℓ) := p.property
  have inj : Function.Injective (first (graph q)) := by
    intro p r h
    exact Subtype.ext (Prod.ext h (show second _ p = second _ r by rw [eq, eq, h]))
  have surj : Function.Surjective (first (graph q)) :=
    fun x => ⟨⟨(x, x * (q : ZMod ℓ)), rfl⟩, rfl⟩
  refine ⟨⟨inj, surj⟩, ?_, ?_⟩
  · intro p r h
    rw [eq, eq, q.mul_left_inj] at h
    exact inj h
  · intro y
    obtain ⟨p, hp⟩ := surj (y * (↑q⁻¹ : ZMod ℓ))
    exact ⟨p, by rw [eq, hp, mul_assoc, q.inv_mul, mul_one]⟩

theorem order [NeZero ℓ] (q : (ZMod ℓ)ˣ) : Nat.card (graph q) = ℓ := by
  rw [Nat.card_congr (Equiv.ofBijective _ (projections q).1), Nat.card_eq_fintype_card, ZMod.card]

theorem identity_iff (q r : (ZMod ℓ)ˣ) : graph q = graph r ↔ r = q := by
  constructor
  · intro h
    have hp : ((1, (q : ZMod ℓ)) : ZMod ℓ × ZMod ℓ) ∈ graph q := (one_mul (q : ZMod ℓ)).symm
    rw [h] at hp
    change (q : ZMod ℓ) = 1 * (r : ZMod ℓ) at hp
    exact Units.ext (by simpa only [one_mul] using hp.symm)
  · rintro rfl
    rfl

/-- An order ℓ subgroup of the ℓ-torsion with both coordinate projections
injective has one and only one unit label. -/
theorem classify [NeZero ℓ] (H : AddSubgroup (ZMod ℓ × ZMod ℓ))
    (hc : Nat.card H = ℓ) (hi : Function.Injective (first H))
    (hj : Function.Injective (second H)) : ∃! q, H = graph q := by
  have card : Nat.card H = Nat.card (ZMod ℓ) := by
    rw [hc, Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨p, hp⟩ := ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,card⟩).2 1
  obtain ⟨r, hr⟩ := ((Nat.bijective_iff_injective_and_card _).mpr ⟨hj,card⟩).2 1
  let z := second H p
  have generator : ((1, z) : ZMod ℓ × ZMod ℓ) ∈ H := by
    rw [← hp]
    exact p.property
  have mem (x : ZMod ℓ) : (x, x*z) ∈ H := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
    simpa [Prod.smul_mk, zsmul_eq_mul, hn] using H.zsmul_mem generator n
  have relation (u : H) : second H u = first H u * z := by
    have h : u = ⟨_, mem (first H u)⟩ := hi rfl
    exact congrArg (second H) h
  let q := Units.mkOfMulEqOne z (first H r)
    (show z * first H r = 1 by rw [mul_comm, ← relation, hr])
  have eq : H = graph q := by
    ext ⟨x,y⟩
    constructor
    · exact fun h => relation ⟨_,h⟩
    · intro h
      change y = x*z at h
      rw [h]
      exact mem x
  exact ⟨q,eq,fun s hs => (identity_iff q s).mp (eq.symm.trans hs)⟩

/-- The signed interchange of the two rods under interval reversal. -/
def flip : (ZMod ℓ × ZMod ℓ) →+ (ZMod ℓ × ZMod ℓ) where
  toFun p := (-p.2,-p.1)
  map_zero' := by simp
  map_add' := by intros; simp [add_comm]

theorem flip_map (q : (ZMod ℓ)ˣ) : (graph q).map flip = graph q⁻¹ := by
  ext ⟨x,y⟩
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩, hp, e⟩
    change v = u * (q : ZMod ℓ) at hp
    rw [← e]
    change -u = -v * (↑q⁻¹ : ZMod ℓ)
    rw [hp, neg_mul, mul_assoc, q.mul_inv, mul_one]
  · intro h
    change y = x * (↑q⁻¹ : ZMod ℓ) at h
    refine ⟨(-y,-x), ?_, ?_⟩
    · change -x = -y * (q : ZMod ℓ)
      rw [h, neg_mul, mul_assoc, q.inv_mul, mul_one]
    · change (- -x, - -y) = (x,y)
      simp

theorem flip_iff (q r : (ZMod ℓ)ˣ) : (graph q).map flip = graph r ↔ r = q⁻¹ := by
  rw [flip_map, identity_iff]

#print axioms cyclic
#print axioms projections
#print axioms order
#print axioms identity_iff
#print axioms classify
#print axioms flip_map
#print axioms flip_iff
end PC3461.NegativeLens
