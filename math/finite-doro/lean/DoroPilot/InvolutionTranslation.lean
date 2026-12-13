import DoroPilot.DiagonalTriality

/-! # An involution class moved by the triality rotation

We use the isolated-involution form of Glauberman's Z*-theorem in the split
extension by the reflection alone. The even-order statement used here is the
simple-group consequence of the odd order theorem.
-/

namespace Doro

open SemidirectProduct

/-- The Z*-theorem in the form “an isolated involution is central modulo a
normal subgroup of odd order”. -/
def GlaubermanZStar : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (t : G), orderOf t = 2 →
    (∀ u : G, IsConj t u → Commute t u → u = t) →
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N

/-- Every finite nonabelian simple group has even order. -/
def SimpleEvenOrder : Prop :=
  ∀ (B : Type) [Group B] [Finite B] [IsSimpleGroup B], ¬ IsMulCommutative B → Even (Nat.card B)

variable {B : Type} [Group B] [Finite B] [IsSimpleGroup B] {r s : MulAut B}

/-- If the reflection acts on a finite nonabelian simple group, its twisted
commutator set contains an involution. -/
theorem exists_involution_translation (hZ : GlaubermanZStar) (hFT : SimpleEvenOrder)
    (hn : ¬ IsMulCommutative B) (hs : ∀ x, s (s x) = x) (hne : s ≠ 1) :
    ∃ x : B, orderOf (x⁻¹ * s x) = 2 := by
  let A := Subgroup.zpowers s
  let φ : A →* MulAut B := A.subtype
  let G := B ⋊[φ] A
  let j : B →* G := inl
  let a : A := ⟨s, Subgroup.mem_zpowers s⟩
  let t : G := inr a
  let : Finite G := Finite.of_injective (fun u : G => (u.left, u.right))
    (fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have ht : orderOf t = 2 := by
    apply orderOf_eq_prime
    · have ha : a * a = 1 := Subtype.ext (MulEquiv.ext hs)
      change (inr a : G)^2 = 1
      rw [pow_two, ← map_mul, ha, map_one]
    · intro e
      have ea : a = 1 := congrArg SemidirectProduct.right e
      exact hne (congrArg Subtype.val ea)
  have prod (x : B) : j x⁻¹ * t * (j x⁻¹)⁻¹ * t⁻¹ = j (x⁻¹ * s x) := by
    rw [map_inv, inv_inv, map_mul, map_inv]
    have e : j (s x) = t * j x * t⁻¹ := by
      change inl (φ a x) = (inr a : G) * inl x * (inr a)⁻¹
      rw [inl_aut, map_inv]
    simp only [e, mul_assoc]
  by_contra! hnone
  have iso (u : G) (hc : IsConj t u) (hu : Commute t u) : u = t := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    have commute : Commute (inr g.right : G) t := by
      have ha : Commute g.right a := mul_comm' _ _
      exact ha.map (inr : A →* G)
    have hg : g * t * g⁻¹ = j g.left * t * (j g.left)⁻¹ := by
      conv_lhs => rw [← inl_left_mul_inr_right g]
      rw [mul_inv_rev, mul_assoc _ _ t, commute.eq]
      change _ = inl g.left * t * (inl g.left : G)⁻¹
      group
    rw [hg] at hu ⊢
    have e := prod g.left⁻¹
    rw [inv_inv] at e
    by_contra hne'
    apply hnone g.left⁻¹
    rw [inv_inv]
    apply orderOf_eq_prime
    · apply (inl_injective (φ := φ))
      change j _ = j _
      rw [map_pow, map_one, ← e]
      have tu : (j g.left * t * (j g.left)⁻¹)^2 = 1 := by
        rw [conj_pow, show t^2 = 1 by rw [← ht, pow_orderOf_eq_one], mul_one, mul_inv_cancel]
      rw [hu.symm.inv_right.mul_pow, tu, inv_pow, show t^2 = 1 by
        rw [← ht, pow_orderOf_eq_one], inv_one, mul_one]
    · intro h1
      rw [h1, map_one] at e
      exact hne' (mul_inv_eq_one.mp e)
  obtain ⟨N, hnN, hodd, hcomm⟩ := hZ G t ht iso
  have htriv : N.comap j = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap j)).resolve_right
    intro htop
    have hd := Subgroup.card_comap_dvd_of_injective N j inl_injective
    rw [htop, Subgroup.card_top] at hd
    exact Nat.not_even_iff_odd.mpr (Odd.of_dvd_nat hodd hd) (hFT B hn)
  apply hne
  ext x
  have hx : x⁻¹ * s x ∈ N.comap j := by
    rw [Subgroup.mem_comap, ← prod]; exact hcomm _
  rw [htriv, Subgroup.mem_bot] at hx
  exact (inv_mul_eq_one.mp hx).symm

omit [Finite B] [IsSimpleGroup B] in
/-- Any source of involutions among reflection commutators forces the
rotation to move an involution class. -/
theorem AutomorphismTriality.moved_of_involution (T : AutomorphismTriality r s)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x)
    (supply : s ≠ 1 → ∃ x, orderOf (x⁻¹ * s x) = 2) :
    ∃ t : B, orderOf t = 2 ∧ ¬ IsConj (r t) t := by
  have hne : s ≠ 1 := by
    intro h
    obtain ⟨x, hx⟩ := hm
    subst s
    have h2 (u : B) : r (r u) = u := T.dihedral u
    have h1 : r x = x := (congrArg r (h2 x)).symm.trans (T.cube x)
    exact hx.elim (fun f => f h1) (fun f => f rfl)
  obtain ⟨x, hx⟩ := supply hne
  refine ⟨_, hx, fun hc => ?_⟩
  have h := orderOf_dvd_of_pow_eq_one (T.cube_of_isConj x hc)
  rw [hx] at h
  exact (by decide : ¬ 2 ∣ 3) h

/-- The rotation moves an involution class. -/
theorem exists_moved_involution (hZ : GlaubermanZStar) (hFT : SimpleEvenOrder)
    (hn : ¬ IsMulCommutative B) (T : AutomorphismTriality r s)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) :
    ∃ t : B, orderOf t = 2 ∧ ¬ IsConj (r t) t :=
  T.moved_of_involution hm (exists_involution_translation hZ hFT hn T.square)

end Doro
