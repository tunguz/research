import DoroPilot.Basic
import DoroPilot.Statement

/-!
# Proposition 5.2 (loop algebra): nuclei, centralizer of `Mlt(L)`, and the block argument

This file proves the loop-theoretic facts about a Moufang loop `L` that the proof of
Proposition 5.2 uses to justify `LoopInputs.center` and `LoopInputs.fixed_σ`
(`LowerCentral.lean`), together with parametric transfer lemmas (`center_of_embed`,
`center_of_embed_of_nucleus`, and, for `[Finite L]`, `fixed_σ_of_embed`) discharging both
properties along any injective homomorphism `φ : mlt L →* 𝔾` into a group `𝔾` with an element
`σ` intertwining conjugation by `jperm` with right conjugation by `σ`.  `CanonicalTriality.lean`
constructs Glauberman's canonical triality on `Mlt(L)` (the rotation `ρ`, the `S₃` relations,
the triality identity, `G = [G, S]`), the concrete ambient group `canonAmbient` (`mlt L ⋊ S₃`,
for `hN : nucleus L = {1}`), and `c³ = 1`. The argument in `Containment.lean` combines these results
with Lemma 5.1 to supply all the inputs from the loop.

The relevant passages of the draft are:

> The three nuclei of a Moufang loop coincide, and `Z(L) = C(L) ∩ Nuc(L)`.  (§1)

> For a loop `L` write `L_x(y) = xy`, `R_x(y) = yx` and `G = Mlt(L) = ⟨L_x, R_x : x ∈ L⟩`.
> These permutations are composed as functions, with the rightmost permutation applied first.
> The stabilizer of `1` is `Inn(L)`.  (§5)

> The reflection is conjugation by the inversion permutation `j : x ↦ x⁻¹`, since
> `j L_x j = R_x⁻¹` and `j R_x j = L_x⁻¹`.  (Proposition 5.2, proof)

> Finally `Λ_d = γ_d(N)` is a subgroup of the original permutation group `G`.  Let `V` be as in
> the statement, viewed as a normal elementary abelian `S`-stable subgroup of `G`.  Its orbit
> `B = V(1)` is a block for `G` since `V ⊴ G`, and has odd size.  If `f ∈ V⁺`, then `fj = jf`,
> so `x = f(1) = x⁻¹`.  If `x ≠ 1`, the permutation `L_x` is an involution without fixed points.
> As `L_x(1) = x ∈ B`, it stabilizes `B`, contradicting the odd size of `B`.  Thus every element
> of `V⁺` fixes `1`.  A `G`-invariant subspace contained in `V⁺` is a normal subgroup in the
> point stabilizer of a faithful transitive permutation group, hence is trivial.
> (Proposition 5.2, proof)

> If `f ∈ V^Γ`, it commutes with every `L_y, R_y`.  For `b = f(1)` this gives `f(x) = bx = xb`
> and `b(xy) = (bx)y` for all `x, y ∈ L`.  Thus `b` is left nuclear, and in a Moufang loop the
> three nuclei coincide.  The hypothesis on the nucleus implies `b = 1` and `f = 1`.  This
> proves `V^Γ = 0`.  (Proposition 5.2, proof)

Mathlib's `Equiv.Perm L` composes functions with the rightmost applied first
(`(f * g) x = f (g x)`), matching the draft.  We write the loop center `Z(L)` inline as
`commutant L ∩ nucleus L`.  We do not register a global `Inv L` instance on `MoufangLoop L`,
to avoid conflicting with existing `Inv` instances; instead `loopInv` is a plain definition.

* **Translations, `Mlt(L)` and `Inn(L)`.**  For any `Loop L`, `Lperm a` and `Rperm a` are the
  left and right translations, `mlt L` is the subgroup they generate in `Equiv.Perm L`, `inn L`
  is the stabilizer of `1` in `mlt L`, and `mlt L` acts transitively on `L`
  (`mlt_isPretransitive`).  Any subgroup of `Equiv.Perm α` normalized by a transitive subgroup
  and fixing a point is trivial (`eq_bot_of_fix_of_transitive`, `eq_bot_of_fix_one`); forward
  invariance under right conjugation by left translations alone suffices
  (`eq_bot_of_fix_one_of_Lperm`).
* **Inverse properties.**  From the Moufang identity `(xy)(zx) = (x(yz))x`, we derive the
  flexible law (`MoufangLoop.flexible`), the mirror Moufang law (`MoufangLoop.moufang_mirror`),
  the two-sided inverse `loopInv` with the left and right inverse properties, and the
  antiautomorphic inverse property `(xy)⁻¹ = y⁻¹ x⁻¹` (`loopInv_mul_rev`, derived from the
  inverse properties alone in `inv_mul_rev_of_ip`).
* **Nuclei coincide.**  In any magma `[Mul L]` with a map `inv : L → L` satisfying just
  `hl : ∀ x y, inv x * (x * y) = y` and `hr : ∀ x y, (x * y) * inv y = x` (no identity element
  needed), `inv` is automatically an involution (`inv_inv_of_ip`), the companion laws
  `x * (inv x * y) = y` and `(x * inv y) * y = x` follow (`mul_inv_cancel_left_of_ip`,
  `inv_mul_cancel_right_of_ip`), and the left, middle and right nuclei coincide
  (`leftNucleus_subset_middleNucleus_of_ip`, `leftNucleus_subset_rightNucleus_of_ip`,
  `middleNucleus_subset_leftNucleus_of_ip`, `rightNucleus_subset_leftNucleus_of_ip`).  (If any
  nucleus is nonempty under `hl` and `hr`, the magma automatically has a unique two-sided
  identity, so identity-less single-`inv` IP quasigroups have empty nuclei, while non-Moufang
  IP loops witness nontrivial coinciding nuclei.)  In particular, for every Moufang loop, all
  three coincide with `nucleus L` (`leftNucleus_eq_nucleus`, `middleNucleus_eq_nucleus`,
  `rightNucleus_eq_nucleus`).
* **Commuting maps and centralizer (`LoopInputs.center`).**  In any `Loop L` (even without
  `MoufangLoop L` or coincidence of nuclei), a map commuting with both all `L_y` and all `R_y`
  sends `1` into all three nuclei directly (`commuting_map_mem_all_nuclei`, carrying `[Loop L]`).
  For `MoufangLoop L` (the typeclass of `commutant`, `nucleus`, and
  `commuting_map_is_translation` in `Statement.lean`, though none of the proofs below invokes
  `MoufangLoop.moufang`), `commuting_map_mem_center` derives `f 1 ∈ commutant L ∩ nucleus L`
  directly from `commuting_map_is_translation` with no Lean axioms.  Trivial center already
  yields `Subgroup.centralizer (mlt L : Set (Equiv.Perm L)) = ⊥`
  (`centralizer_mlt_eq_bot_of_center`), `eq_one_of_rc_mlt_eq_self_of_center`, and
  `center_mlt_eq_bot_of_center`; `center_eq_singleton_of_nucleus` gives `centralizer_mlt_eq_bot`,
  `eq_one_of_rc_mlt_eq_self`, and `center_mlt_eq_bot` under `nucleus L = {1}`.
  `center_of_embed` transfers the two-sided `eq_one_of_rc_mlt_eq_self_of_center` (under
  `hZ : commutant L ∩ nucleus L = {1}`) along any injective `φ : mlt L →* 𝔾` for elements of
  `φ.range`, and `center_of_embed_of_nucleus` specializes it to `nucleus L = {1}`.
  Independently, using coincidence of nuclei, when `nucleus L = {1}`, commuting with right
  translations alone—or left translations alone—already forces `f = id`
  (`eq_id_of_commutes_right`, `eq_id_of_commutes_left`, `centralizer_range_Rperm_eq_bot`,
  `centralizer_range_Lperm_eq_bot`).
* **Inversion permutation `j`.**  `jperm` is the involution `x ↦ loopInv x` in `Equiv.Perm L`.
  It conjugates `Lperm x` to `(Rperm x)⁻¹ = Rperm (loopInv x)` and `Rperm x` to
  `(Lperm x)⁻¹ = Lperm (loopInv x)` (`jperm_Lperm_jperm`, `jperm_Rperm_jperm`,
  `jperm_Lperm_jperm_inv`, `jperm_Rperm_jperm_inv`, `rc_Lperm_jperm`, `rc_Rperm_jperm`), so it
  stabilizes `mlt L` (`rc_jperm_mem_mlt`) and induces an automorphism `jpermAut L` with
  `(jpermAut L)² = 1` (`jpermAut_mul_self`).  Any element `σ` acting on the image of `mlt L`
  by `L_x^σ = R_x⁻¹` and `R_x^σ = L_x⁻¹` agrees with conjugation by `jperm` on all of `mlt L`
  (`rc_eq_jperm_of_gens`).  For `c ∈ commutant L`, `Lperm c = Rperm c` (`Lperm_eq_Rperm_iff`)
  and `rc (Lperm c) jperm = (Lperm c)⁻¹` (`rc_Lperm_jperm_of_mem_commutant`).
* **Block argument (`LoopInputs.fixed_σ`).**  If `V ≤ Equiv.Perm L` is normalized by `mlt L`,
  its orbit `B = MulAction.orbit V 1` is a block for `mlt L` (`isBlock_orbit_of_norm`).  The
  formal proof accesses orbit stability directly via `mapsTo_orbit_of_norm`: if `B` has odd
  `Nat.card` (which forces `B` finite, as `Nat.card` is `0` for infinite types), any `f ∈ V`
  commuting with `jperm` fixes `1` (`apply_one_eq_one_of_rc_jperm`; only normalization by
  `Lperm (f 1)` is used, `apply_one_eq_one_of_rc_jperm_of_Lperm`).  Combining with
  `eq_bot_of_fix_one` gives triviality for `W ≤ V` with `Odd (Nat.card (V(1)))`
  (`eq_bot_of_le_odd_card_orbit_of_rc_jperm`, directly matching the draft's block `V(1)`), and
  directly with block `W(1)` when `W(1)` has odd size (`eq_bot_of_odd_card_orbit_of_rc_jperm`,
  or only `L_y`-normalization in `eq_bot_of_odd_card_orbit_of_Lperm_of_rc_jperm`), when `W` has
  odd order (`eq_bot_of_odd_card_of_rc_jperm`), when `W` is a `p`-group for any odd `p` (not
  necessarily prime) with finite orbit `W(1)` (`eq_bot_of_isPGroup_of_rc_jperm`), and in
  particular for `p = 3` (`eq_bot_of_isPGroup_three_of_rc_jperm`) or `W ≤ N` with
  `IsPGroup 3 N` (`eq_bot_of_le_isPGroup_of_rc_jperm`, without requiring `N` normalized by
  `mlt L`).  Neither `V` nor `W` need be abelian, elementary abelian, `ρ`-stable, simple, or
  (inside `Equiv.Perm L`) contained in `mlt L`; `V` needs no `jperm`-stability at all, while
  `W` is centralized by `jperm`.  For `[Finite L]`, `fixed_σ_of_embed` transfers the `3`-group
  result to `W ≤ N ≤ φ.range` along an injective `φ : mlt L →* 𝔾` into `𝔾` with `σ` acting by
  right conjugation as `jpermAut L` (here `N ≤ φ.range`, via `W ≤ N`, ensures every `x ∈ W`
  pulls back along `φ` into `mlt L ≤ Equiv.Perm L`, where the intertwining hypothesis rewrites
  `rc (φ w) σ = φ w` via `jperm` and the pulled-back subgroup `W₀ ≤ mlt L` satisfies `W₀ = ⊥`,
  yielding `W = ⊥`).
-/

namespace Doro

/-! ### Left, middle and right nuclei -/

section NucleiDefs

variable (L : Type*) [Mul L]

/-- The left nucleus `N_λ(L) = {a : (ax)y = a(xy) for all x, y}`. -/
def leftNucleus : Set L := {a | ∀ x y : L, (a * x) * y = a * (x * y)}

/-- The middle nucleus `N_μ(L) = {a : (xa)y = x(ay) for all x, y}`. -/
def middleNucleus : Set L := {a | ∀ x y : L, (x * a) * y = x * (a * y)}

/-- The right nucleus `N_ρ(L) = {a : (xy)a = x(ya) for all x, y}`. -/
def rightNucleus : Set L := {a | ∀ x y : L, (x * y) * a = x * (y * a)}

end NucleiDefs

/-! ### General permutation helpers: conjugation, point stabilizers and blocks -/

section PermHelpers

open scoped Pointwise

/-- Right conjugation fixes `x` iff `x` and `y` commute. -/
theorem rc_eq_self_iff {𝔾 : Type*} [Group 𝔾] (x y : 𝔾) :
    rc x y = x ↔ x * y = y * x := by
  rw [rc, mul_assoc, inv_mul_eq_iff_eq_mul]

variable {α : Type*}

/-- **Proposition 5.2, proof (point-stabilizer step).**  A subgroup `W` of `Equiv.Perm α`
normalized by a transitive subgroup `G` and fixing a point `a` is trivial.  (Faithfulness is
built into `W ≤ Equiv.Perm α`, and `W` need not lie in `G`.) -/
theorem eq_bot_of_fix_of_transitive {G W : Subgroup (Equiv.Perm α)}
    (hG : MulAction.IsPretransitive G α) (hnorm : ∀ g ∈ G, ∀ w ∈ W, rc w g ∈ W)
    {a : α} (hfix : ∀ w ∈ W, w a = a) : W = ⊥ := by
  refine eq_bot_iff.2 fun w hw => Equiv.Perm.ext fun y => ?_
  obtain ⟨⟨g, hg⟩, rfl⟩ := hG.exists_smul_eq a y
  have h1 : (g * rc w g) a = g a := congrArg g (hfix _ (hnorm g hg w hw))
  simpa [rc, mul_assoc] using h1

/-- If `g` normalizes `V ≤ Equiv.Perm α`, then `g • V(a) = V(g a)`. -/
theorem smul_orbit_eq_orbit_smul_of_norm {V : Subgroup (Equiv.Perm α)} {g : Equiv.Perm α}
    (h1 : ∀ v ∈ V, rc v g⁻¹ ∈ V) (h2 : ∀ v ∈ V, rc v g ∈ V) (a : α) :
    g • MulAction.orbit V a = MulAction.orbit V (g a) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
    exact ⟨⟨rc v g⁻¹, h1 v hv⟩, by simp [rc]⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact ⟨rc v g a, ⟨⟨rc v g, h2 v hv⟩, rfl⟩, by simp [rc]⟩

/-- If `G` normalizes `V ≤ Equiv.Perm α`, every `V`-orbit is a block for `G`
(an analogue of `MulAction.IsBlock.orbit_of_normal` for permutation subgroups, without
requiring `V ≤ G`). -/
theorem isBlock_orbit_of_norm {G V : Subgroup (Equiv.Perm α)}
    (hnorm : ∀ g ∈ G, ∀ v ∈ V, rc v g ∈ V) (a : α) :
    MulAction.IsBlock G (MulAction.orbit V a) := by
  rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
  intro ⟨g, hg⟩
  have hsmul : (⟨g, hg⟩ : G) • MulAction.orbit V a = g • MulAction.orbit V a := rfl
  rw [hsmul, smul_orbit_eq_orbit_smul_of_norm (hnorm g⁻¹ (inv_mem hg)) (hnorm g hg) a]
  exact MulAction.orbit.eq_or_disjoint (g a) a

/-- If right conjugation by `g⁻¹` maps `V` into `V` (`∀ v ∈ V, rc v g⁻¹ ∈ V`, i.e.
`g V g⁻¹ ≤ V`) and `g a ∈ V(a)`, then `g` maps `V(a)` into `V(a)`. -/
theorem mapsTo_orbit_of_norm {V : Subgroup (Equiv.Perm α)} {g : Equiv.Perm α} {a : α}
    (hnorm : ∀ v ∈ V, rc v g⁻¹ ∈ V) (hga : g a ∈ MulAction.orbit V a) :
    Set.MapsTo g (MulAction.orbit V a) (MulAction.orbit V a) := by
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  rw [← MulAction.orbit_eq_iff.2 hga]
  exact ⟨⟨rc v g⁻¹, hnorm v hv⟩, by simp [rc]⟩

/-- If a subgroup `V ≤ Equiv.Perm α` has odd `Nat.card` (which forces `V` to be finite), every
`V`-orbit has odd cardinality. -/
theorem odd_card_orbit_of_odd_card {V : Subgroup (Equiv.Perm α)}
    (hV : Odd (Nat.card V)) (a : α) : Odd (Nat.card (MulAction.orbit V a)) :=
  hV.of_dvd_nat <| by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer V a)]
    exact Subgroup.index_dvd_card _

/-- A finite orbit of a `p`-subgroup for any odd `p` (not necessarily prime) has odd
cardinality, without assuming `V` itself is finite (by Cauchy's theorem on the image of `V` in
`Equiv.Perm (MulAction.orbit V a)`). -/
theorem odd_card_orbit_of_isPGroup {V : Subgroup (Equiv.Perm α)} {p : ℕ}
    (hp : Odd p) (hV : IsPGroup p V) (a : α)
    [Finite (MulAction.orbit V a)] : Odd (Nat.card (MulAction.orbit V a)) := by
  let ψ : V →* Equiv.Perm (MulAction.orbit V a) :=
    MulAction.toPermHom V (MulAction.orbit V a)
  have hoddH : Odd (Nat.card ψ.range) := by
    by_contra heven
    have h2 : 2 ∣ Nat.card ψ.range := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 heven)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨⟨y, v, hv⟩, hy⟩ := exists_prime_orderOf_dvd_card' 2 h2
    obtain ⟨k, hk⟩ := hV v
    have hpow : (⟨y, v, hv⟩ : ψ.range) ^ p ^ k = 1 :=
      Subtype.ext (by simp [← hv, ← map_pow, hk])
    have hdvd : 2 ∣ p ^ k := hy ▸ orderOf_dvd_of_pow_eq_one hpow
    exact Nat.not_even_iff_odd.2 hp.pow (even_iff_two_dvd.2 hdvd)
  let a₀ : MulAction.orbit V a := ⟨a, MulAction.mem_orbit_self a⟩
  have htrans : MulAction.orbit ψ.range a₀ = Set.univ :=
    Set.eq_univ_iff_forall.2 fun ⟨_, v, rfl⟩ => ⟨⟨ψ v, v, rfl⟩, rfl⟩
  have hcard : Nat.card (MulAction.orbit V a) = Nat.card (MulAction.orbit ψ.range a₀) := by
    rw [htrans]
    exact (Nat.card_congr (Equiv.Set.univ _)).symm
  rw [hcard]
  exact odd_card_orbit_of_odd_card hoddH a₀

/-- A fixed-point-free involution on a type of odd `Nat.card` is impossible.  (Here `Odd`
forces `Nat.card β ≠ 0`, hence `Finite β`.) -/
private theorem false_of_fixedPointFree_involution {β : Type*}
    (hodd : Odd (Nat.card β)) {φ : β → β} (hinv : ∀ z, φ (φ z) = z)
    (hfix : ∀ z, φ z ≠ z) : False := by
  have : Finite β := Nat.finite_of_card_ne_zero hodd.pos.ne'
  let _ : Fintype β := Fintype.ofFinite β
  classical
  have hf2 : φ^[2 ^ 1] = id := funext hinv
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf2
  have : IsEmpty φ.fixedPoints := ⟨fun ⟨z, hz⟩ => hfix z hz⟩
  have hcard0 : Fintype.card φ.fixedPoints = 0 := Fintype.card_eq_zero
  rw [hcard0, Nat.ModEq, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero,
    ← Nat.card_eq_fintype_card] at hmod
  exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 hmod)

end PermHelpers

/-! ### Translations, the multiplication group, and inner mappings of a loop -/

section LoopTranslations

variable {L : Type*} [Loop L]

/-- Left cancellation in a loop. -/
protected theorem Loop.mul_left_cancel {a x y : L} (h : a * x = a * y) : x = y :=
  (Loop.left_bij a).1 h

/-- Right cancellation in a loop. -/
protected theorem Loop.mul_right_cancel {a x y : L} (h : x * a = y * a) : x = y :=
  (Loop.right_bij a).1 h

/-- Left translation `L_a : x ↦ a * x` as a permutation of `L`. -/
noncomputable def Lperm (a : L) : Equiv.Perm L :=
  Equiv.ofBijective (fun x => a * x) (Loop.left_bij a)

/-- Right translation `R_a : x ↦ x * a` as a permutation of `L`. -/
noncomputable def Rperm (a : L) : Equiv.Perm L :=
  Equiv.ofBijective (fun x => x * a) (Loop.right_bij a)

theorem Lperm_apply (a x : L) : Lperm a x = a * x := rfl

theorem Rperm_apply (a x : L) : Rperm a x = x * a := rfl

theorem Lperm_one : Lperm (1 : L) = 1 :=
  Equiv.Perm.ext fun x => Loop.one_mul x

theorem Rperm_one : Rperm (1 : L) = 1 :=
  Equiv.Perm.ext fun x => Loop.mul_one x

theorem Lperm_injective : Function.Injective (Lperm : L → Equiv.Perm L) := fun a b h => by
  have := congrArg (fun f : Equiv.Perm L => f 1) h
  simpa only [Lperm_apply, Loop.mul_one] using this

theorem Rperm_injective : Function.Injective (Rperm : L → Equiv.Perm L) := fun a b h => by
  have := congrArg (fun f : Equiv.Perm L => f 1) h
  simpa only [Rperm_apply, Loop.one_mul] using this

theorem Lperm_eq_one_iff {a : L} : Lperm a = 1 ↔ a = 1 := by
  rw [← Lperm_one, Lperm_injective.eq_iff]

theorem Rperm_eq_one_iff {a : L} : Rperm a = 1 ↔ a = 1 := by
  rw [← Rperm_one, Rperm_injective.eq_iff]

/-- For `a ≠ 1`, the left translation `L_a` has no fixed points. -/
theorem Lperm_apply_ne_self {a : L} (ha : a ≠ 1) (x : L) : Lperm a x ≠ x := fun h =>
  ha (Loop.mul_right_cancel (h.trans (Loop.one_mul x).symm))

end LoopTranslations

/-- The multiplication group `Mlt(L) = ⟨L_x, R_x : x ∈ L⟩` in `Equiv.Perm L`. -/
noncomputable def mlt (L : Type*) [Loop L] : Subgroup (Equiv.Perm L) :=
  Subgroup.closure (Set.range Lperm ∪ Set.range Rperm)

/-- The inner mapping group `Inn(L)`: the stabilizer of `1` in `Mlt(L)` (§5). -/
noncomputable def inn (L : Type*) [Loop L] : Subgroup (mlt L) :=
  MulAction.stabilizer (mlt L) (1 : L)

section LoopMlt

variable {L : Type*} [Loop L]

theorem mem_inn_iff {g : mlt L} : g ∈ inn L ↔ g.val 1 = 1 := Iff.rfl

theorem Lperm_mem_mlt (a : L) : Lperm a ∈ mlt L :=
  Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)

theorem Rperm_mem_mlt (a : L) : Rperm a ∈ mlt L :=
  Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)

/-- `Mlt(L)` acts transitively on `L` (in fact `Lperm y * (Lperm x)⁻¹` sends `x` to `y`). -/
theorem mlt_isPretransitive : MulAction.IsPretransitive (mlt L) L :=
  ⟨fun x y => by
    refine ⟨⟨Lperm y * (Lperm x)⁻¹,
      mul_mem (Lperm_mem_mlt y) (inv_mem (Lperm_mem_mlt x))⟩, ?_⟩
    change Lperm y ((Lperm x)⁻¹ x) = y
    have hx : (Lperm x)⁻¹ x = 1 := by
      rw [Equiv.Perm.inv_def, (Lperm x).symm_apply_eq]
      exact (Loop.mul_one x).symm
    rw [hx, Lperm_apply, Loop.mul_one]⟩

/-- Any subgroup of `Equiv.Perm L` normalized by `mlt L` whose elements all fix `1` is
trivial (in particular, any normal subgroup of `mlt L` contained in `inn L` is trivial). -/
theorem eq_bot_of_fix_one {W : Subgroup (Equiv.Perm L)}
    (hnorm : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W) (hfix : ∀ w ∈ W, w 1 = 1) : W = ⊥ :=
  eq_bot_of_fix_of_transitive mlt_isPretransitive hnorm hfix

/-- Only forward invariance under right conjugation by the left translations
(`∀ y, ∀ w ∈ W, rc w (Lperm y) ∈ W`) is needed in `eq_bot_of_fix_one`. -/
theorem eq_bot_of_fix_one_of_Lperm {W : Subgroup (Equiv.Perm L)}
    (hnorm : ∀ y : L, ∀ w ∈ W, rc w (Lperm y) ∈ W) (hfix : ∀ w ∈ W, w 1 = 1) : W = ⊥ := by
  refine eq_bot_iff.2 fun w hw => Equiv.Perm.ext fun y => ?_
  have h1 : (Lperm y * rc w (Lperm y)) 1 = Lperm y 1 :=
    congrArg (Lperm y) (hfix _ (hnorm y w hw))
  simpa [rc, mul_assoc, Lperm_apply, Loop.mul_one] using h1

/-- A map commuting with every right translation `R_y` is left translation by `f 1`, and
`f 1` lies in the left nucleus.  (This is the half of `commuting_map_is_translation` that
does not use left translations, and needs only `Loop L`.) -/
theorem commuting_right_is_leftTranslation (f : L → L)
    (hR : ∀ y x, f (x * y) = f x * y) :
    (∀ x, f x = f 1 * x) ∧ f 1 ∈ leftNucleus L := by
  have hf : ∀ x, f x = f 1 * x := fun x => by
    have := hR x 1; rwa [Loop.one_mul] at this
  refine ⟨hf, fun x y => ?_⟩
  rw [← hf, ← hf, hR]

/-- Symmetric half: a map commuting with every left translation `L_y` is right translation
by `f 1`, and `f 1` lies in the right nucleus. -/
theorem commuting_left_is_rightTranslation (f : L → L)
    (hL : ∀ y x, f (y * x) = y * f x) :
    (∀ x, f x = x * f 1) ∧ f 1 ∈ rightNucleus L := by
  have hf : ∀ x, f x = x * f 1 := fun x => by
    have := hL x 1; rwa [Loop.mul_one] at this
  refine ⟨hf, fun x y => ?_⟩
  rw [← hf, ← hf, hL]

/-- In any loop (in fact any unital magma), a map commuting with *both* every left and every
right translation is two-sided translation by `f 1`, and `f 1` lies in all three nuclei
directly—without `MoufangLoop L` or coincidence of the three nuclei. -/
theorem commuting_map_mem_all_nuclei (f : L → L) (hL : ∀ y x, f (y * x) = y * f x)
    (hR : ∀ y x, f (x * y) = f x * y) :
    (∀ x, f x = f 1 * x ∧ f x = x * f 1) ∧
      f 1 ∈ leftNucleus L ∧ f 1 ∈ middleNucleus L ∧ f 1 ∈ rightNucleus L := by
  obtain ⟨hfR, hNl⟩ := commuting_right_is_leftTranslation f hR
  obtain ⟨hfL, hNr⟩ := commuting_left_is_rightTranslation f hL
  refine ⟨fun x => ⟨hfR x, hfL x⟩, hNl, fun x y => ?_, hNr⟩
  rw [← hfL x, ← hR, hL, ← hfR y]

end LoopMlt

/-! ### Coincidence of the three nuclei from the inverse properties alone -/

section InverseProperty

variable {L : Type*} [Mul L] {inv : L → L}

/-- In a magma, `inv x * (x * y) = y` alone implies `x * (inv x * y) = y`. -/
theorem mul_inv_cancel_left_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y) (x y : L) :
    x * (inv x * y) = y := by
  have h := congrArg (fun z => inv (inv x) * z) (hl x (inv x * y))
  rwa [hl (inv x), hl (inv x)] at h

/-- In a magma, `(x * y) * inv y = x` alone implies `(x * inv y) * y = x`. -/
theorem inv_mul_cancel_right_of_ip
    (hr : ∀ x y : L, (x * y) * inv y = x) (x y : L) :
    (x * inv y) * y = x := by
  have h := congrArg (fun z => z * inv (inv y)) (hr (x * inv y) y)
  rwa [hr _ (inv y), hr _ (inv y)] at h

/-- Together, `hl` and `hr` force `inv` to be an involution (even without an identity). -/
theorem inv_inv_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    (hr : ∀ x y : L, (x * y) * inv y = x) (x : L) :
    inv (inv x) = x :=
  calc inv (inv x) = (inv (inv x) * x) * inv x := (hr _ x).symm
    _ = (inv (inv x) * (inv x * (x * x))) * inv x := by rw [hl x x]
    _ = (x * x) * inv x := by rw [hl (inv x)]
    _ = x := hr x x

/-- The antiautomorphic inverse property `(xy)⁻¹ = y⁻¹ x⁻¹` follows from the left and right
inverse properties alone (even without an identity element). -/
theorem inv_mul_rev_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    (hr : ∀ x y : L, (x * y) * inv y = x) (x y : L) :
    inv (x * y) = inv y * inv x := by
  have h2 : inv (x * y) * x = inv y :=
    calc inv (x * y) * x = inv (x * y) * ((x * y) * inv y) := by rw [hr]
      _ = inv y := hl _ _
  have h3 : inv y * inv x = inv (x * y) :=
    calc inv y * inv x = (inv (x * y) * x) * inv x := by rw [h2]
      _ = inv (x * y) := hr _ _
  exact h3.symm

/-- In a left inverse-property magma, `a ∈ N_λ` implies `a⁻¹ ∈ N_λ`. -/
theorem inv_mem_leftNucleus_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    {a : L} (ha : a ∈ leftNucleus L) : inv a ∈ leftNucleus L := fun x y => by
  have h := ha (inv a * x) y
  rw [mul_inv_cancel_left_of_ip hl a x] at h
  have := congrArg (fun z => inv a * z) h
  rw [hl a ((inv a * x) * y)] at this
  exact this.symm

/-- In a right inverse-property magma, `a ∈ N_ρ` implies `a⁻¹ ∈ N_ρ`. -/
theorem inv_mem_rightNucleus_of_ip
    (hr : ∀ x y : L, (x * y) * inv y = x)
    {a : L} (ha : a ∈ rightNucleus L) : inv a ∈ rightNucleus L := fun x y => by
  have h := ha x (y * inv a)
  rw [inv_mul_cancel_right_of_ip hr y a] at h
  have := congrArg (fun z => z * inv a) h
  rw [hr (x * (y * inv a)) a] at this
  exact this.symm

/-- In an inverse-property magma (`hl` and `hr` alone), `N_λ ⊆ N_μ`. -/
theorem leftNucleus_subset_middleNucleus_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    (hr : ∀ x y : L, (x * y) * inv y = x) :
    leftNucleus L ⊆ middleNucleus L := fun a ha x y => by
  have h1 : (a * inv (x * a)) * ((x * a) * y) = a * y := by
    rw [ha, hl]
  have h2 : inv (a * inv (x * a)) * (a * y) = (x * a) * y := by
    rw [← h1, hl]
  rw [inv_mul_rev_of_ip hl hr, inv_inv_of_ip hl hr, hr] at h2
  exact h2.symm

/-- In an inverse-property magma (`hl` and `hr` alone), `N_λ ⊆ N_ρ`. -/
theorem leftNucleus_subset_rightNucleus_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    (hr : ∀ x y : L, (x * y) * inv y = x) :
    leftNucleus L ⊆ rightNucleus L := fun a ha x y => by
  have ha' := inv_mem_leftNucleus_of_ip hl ha (inv y) (inv x)
  have h := congrArg inv ha'
  simp only [inv_mul_rev_of_ip hl hr, inv_inv_of_ip hl hr] at h
  exact h.symm

/-- In an inverse-property magma (`hl` and `hr` alone), `N_μ ⊆ N_λ`. -/
theorem middleNucleus_subset_leftNucleus_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    (hr : ∀ x y : L, (x * y) * inv y = x) :
    middleNucleus L ⊆ leftNucleus L := fun a ha x y => by
  have h1 := ha (inv x * inv a) (x * y)
  rw [inv_mul_cancel_right_of_ip hr (inv x) a, hl x y, ← inv_mul_rev_of_ip hl hr a x] at h1
  have h2 := congrArg (fun z => (a * x) * z) h1
  rwa [mul_inv_cancel_left_of_ip hl (a * x) (a * (x * y))] at h2

/-- In an inverse-property magma (`hl` and `hr` alone), `N_ρ ⊆ N_λ`. -/
theorem rightNucleus_subset_leftNucleus_of_ip
    (hl : ∀ x y : L, inv x * (x * y) = y)
    (hr : ∀ x y : L, (x * y) * inv y = x) :
    rightNucleus L ⊆ leftNucleus L := fun a ha x y => by
  have ha' := inv_mem_rightNucleus_of_ip hr ha (inv y) (inv x)
  have h := congrArg inv ha'
  simp only [inv_mul_rev_of_ip hl hr, inv_inv_of_ip hl hr] at h
  exact h.symm

end InverseProperty

/-! ### Inverse properties of Moufang loops -/

section MoufangInverse

variable {L : Type*} [MoufangLoop L]

/-- The flexible law `(xy)x = x(yx)` in a Moufang loop. -/
theorem MoufangLoop.flexible (x y : L) : (x * y) * x = x * (y * x) := by
  have h := MoufangLoop.moufang x 1 y
  rw [Loop.mul_one, Loop.one_mul] at h
  exact h.symm

/-- The mirror middle Moufang law `(xy)(zx) = x((yz)x)` (M2). -/
theorem MoufangLoop.moufang_mirror (x y z : L) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  rw [MoufangLoop.moufang, MoufangLoop.flexible]

/-- The unique two-sided inverse `x⁻¹` in a Moufang loop.  Its Lean signature intentionally
takes `[MoufangLoop L]` so that `loopInv` always denotes a two-sided inverse (in a general
loop, left and right inverses can differ).  The underlying choice of right inverse via
`Loop.left_bij x`, right-inverseness (`mul_loopInv`), uniqueness of the right inverse
(`loopInv_eq_of_mul_eq_one_right`), `loopInv_one`, and `loopInv_injective` (proved below via
`loopInv_loopInv`) mathematically need only `Loop L`, whereas `loopInv_mul`,
`loopInv_eq_of_mul_eq_one_left`, and `loopInv_loopInv` fail in general `Loop L` (here derived
from `MoufangLoop L`).  We avoid a global `Inv L` instance to prevent conflicts. -/
noncomputable def loopInv (x : L) : L :=
  Function.surjInv (Loop.left_bij x).2 1

theorem mul_loopInv (x : L) : x * loopInv x = 1 :=
  Function.surjInv_eq (Loop.left_bij x).2 1

/-- Left inverse property: `x (x⁻¹ z) = z`. -/
theorem mul_loopInv_cancel_left (x z : L) : x * (loopInv x * z) = z := by
  have h := MoufangLoop.moufang x (loopInv x) z
  rw [mul_loopInv, Loop.one_mul] at h
  exact (Loop.mul_right_cancel h).symm

/-- Left inverse property: `x⁻¹ (x z) = z`. -/
theorem loopInv_mul_cancel_left (x z : L) : loopInv x * (x * z) = z :=
  Loop.mul_left_cancel (mul_loopInv_cancel_left x (x * z))

theorem loopInv_mul (x : L) : loopInv x * x = 1 := by
  simpa only [Loop.mul_one] using loopInv_mul_cancel_left x 1

/-- Right inverse property: `(y x⁻¹) x = y`. -/
theorem loopInv_mul_cancel_right (y x : L) : (y * loopInv x) * x = y := by
  have h := MoufangLoop.moufang_mirror x y (loopInv x)
  rw [loopInv_mul, Loop.mul_one] at h
  exact (Loop.mul_left_cancel h).symm

/-- Right inverse property: `(y x) x⁻¹ = y`. -/
theorem mul_loopInv_cancel_right (y x : L) : (y * x) * loopInv x = y :=
  Loop.mul_right_cancel (loopInv_mul_cancel_right (y * x) x)

theorem loopInv_eq_of_mul_eq_one_right {x y : L} (h : x * y = 1) : loopInv x = y :=
  Loop.mul_left_cancel ((mul_loopInv x).trans h.symm)

theorem loopInv_eq_of_mul_eq_one_left {x y : L} (h : y * x = 1) : loopInv x = y :=
  Loop.mul_right_cancel ((loopInv_mul x).trans h.symm)

theorem loopInv_one : loopInv (1 : L) = 1 :=
  loopInv_eq_of_mul_eq_one_right (Loop.mul_one 1)

theorem loopInv_loopInv (x : L) : loopInv (loopInv x) = x :=
  loopInv_eq_of_mul_eq_one_right (loopInv_mul x)

theorem loopInv_injective : Function.Injective (loopInv : L → L) :=
  Function.LeftInverse.injective loopInv_loopInv

/-- Antiautomorphic inverse property: `(x y)⁻¹ = y⁻¹ x⁻¹`. -/
theorem loopInv_mul_rev (x y : L) : loopInv (x * y) = loopInv y * loopInv x :=
  inv_mul_rev_of_ip loopInv_mul_cancel_left mul_loopInv_cancel_right x y

end MoufangInverse

/-! ### The three nuclei of a Moufang loop coincide -/

section MoufangNuclei

variable {L : Type*} [MoufangLoop L]

theorem one_mem_commutant : (1 : L) ∈ commutant L := fun x =>
  (Loop.one_mul x).trans (Loop.mul_one x).symm

theorem one_mem_nucleus : (1 : L) ∈ nucleus L := fun x y => by
  simp only [Loop.one_mul, Loop.mul_one, and_self]

theorem mem_nucleus_of_left {a : L} (ha : a ∈ leftNucleus L) : a ∈ nucleus L :=
  fun x y => ⟨ha x y,
    leftNucleus_subset_middleNucleus_of_ip loopInv_mul_cancel_left
      mul_loopInv_cancel_right ha x y,
    leftNucleus_subset_rightNucleus_of_ip loopInv_mul_cancel_left
      mul_loopInv_cancel_right ha x y⟩

theorem mem_nucleus_of_middle {a : L} (ha : a ∈ middleNucleus L) : a ∈ nucleus L :=
  mem_nucleus_of_left (middleNucleus_subset_leftNucleus_of_ip loopInv_mul_cancel_left
    mul_loopInv_cancel_right ha)

theorem mem_nucleus_of_right {a : L} (ha : a ∈ rightNucleus L) : a ∈ nucleus L :=
  mem_nucleus_of_left (rightNucleus_subset_leftNucleus_of_ip loopInv_mul_cancel_left
    mul_loopInv_cancel_right ha)

/-- **§1 and Proposition 5.2, last paragraph:** the left nucleus equals the nucleus. -/
theorem leftNucleus_eq_nucleus : leftNucleus L = nucleus L :=
  Set.Subset.antisymm (fun _ => mem_nucleus_of_left) fun _ ha x y => (ha x y).1

/-- **§1 and Proposition 5.2, last paragraph:** the middle nucleus equals the nucleus. -/
theorem middleNucleus_eq_nucleus : middleNucleus L = nucleus L :=
  Set.Subset.antisymm (fun _ => mem_nucleus_of_middle) fun _ ha x y => (ha x y).2.1

/-- **§1 and Proposition 5.2, last paragraph:** the right nucleus equals the nucleus. -/
theorem rightNucleus_eq_nucleus : rightNucleus L = nucleus L :=
  Set.Subset.antisymm (fun _ => mem_nucleus_of_right) fun _ ha x y => (ha x y).2.2

theorem loopInv_mem_nucleus {a : L} (ha : a ∈ nucleus L) : loopInv a ∈ nucleus L :=
  mem_nucleus_of_left (inv_mem_leftNucleus_of_ip loopInv_mul_cancel_left
    fun x y => (ha x y).1)

end MoufangNuclei

/-! ### Commuting maps and the centralizer of `Mlt(L)` (`LoopInputs.center`) -/

section Centralizer

variable {L : Type*} [MoufangLoop L]

/-- Trivial nucleus implies trivial loop center `C(L) ∩ Nuc(L) = {1}`. -/
theorem center_eq_singleton_of_nucleus (hN : nucleus L = {1}) :
    commutant L ∩ nucleus L = {1} :=
  Set.Subset.antisymm (fun _ ha => hN ▸ ha.2)
    (Set.singleton_subset_iff.2 ⟨one_mem_commutant, one_mem_nucleus⟩)

/-- A map commuting with every left and right translation sends `1` into the loop center
`Z(L) = C(L) ∩ Nuc(L)`.  Proved directly from `commuting_map_is_translation` without invoking
coincidence of nuclei (and with no Lean axioms; compare `commuting_map_mem_all_nuclei` for
general loops). -/
theorem commuting_map_mem_center (f : L → L) (hL : ∀ y x, f (y * x) = y * f x)
    (hR : ∀ y x, f (x * y) = f x * y) : f 1 ∈ commutant L ∩ nucleus L := by
  obtain ⟨hf, hnucl⟩ := commuting_map_is_translation f hL hR
  exact ⟨fun x => (hf x).1.symm.trans (hf x).2, fun x y =>
    ⟨(hnucl x y).symm,
      by rw [← (hf x).2, ← hR, hL, ← (hf y).1],
      by rw [← (hf (x * y)).2, hL, ← (hf y).2]⟩⟩

/-- If `L` has trivial center `C(L) ∩ Nuc(L) = {1}`, any map commuting with all `L_y` and `R_y`
is the identity. -/
theorem eq_id_of_commutes_center (hZ : commutant L ∩ nucleus L = {1}) (f : L → L)
    (hL : ∀ y x, f (y * x) = y * f x) (hR : ∀ y x, f (x * y) = f x * y) :
    ∀ x, f x = x := by
  have hb : f 1 = 1 := by
    have h := commuting_map_mem_center f hL hR
    rwa [hZ, Set.mem_singleton_iff] at h
  intro x
  rw [((commuting_map_is_translation f hL hR).1 x).1, hb, Loop.one_mul]

/-- If `Nuc(L) = {1}`, commuting with right translations `R_y` alone forces `f = id` (this
one-sided form genuinely uses coincidence of nuclei). -/
theorem eq_id_of_commutes_right (hN : nucleus L = {1}) (f : L → L)
    (hR : ∀ y x, f (x * y) = f x * y) : ∀ x, f x = x := by
  obtain ⟨hf, hnucl⟩ := commuting_right_is_leftTranslation f hR
  have hb : f 1 = 1 := by
    have h := mem_nucleus_of_left hnucl
    rwa [hN, Set.mem_singleton_iff] at h
  intro x
  rw [hf x, hb, Loop.one_mul]

/-- If `Nuc(L) = {1}`, commuting with left translations `L_y` alone forces `f = id` (this
one-sided form genuinely uses coincidence of nuclei). -/
theorem eq_id_of_commutes_left (hN : nucleus L = {1}) (f : L → L)
    (hL : ∀ y x, f (y * x) = y * f x) : ∀ x, f x = x := by
  obtain ⟨hf, hnucl⟩ := commuting_left_is_rightTranslation f hL
  have hb : f 1 = 1 := by
    have h := mem_nucleus_of_right hnucl
    rwa [hN, Set.mem_singleton_iff] at h
  intro x
  rw [hf x, hb, Loop.mul_one]

/-- **Proposition 5.2, last paragraph (`V^Γ = 0`).**  If `Nuc(L) = {1}` and `f : L → L`
commutes with every left and right translation, then `f = id`.  (`hL` is not needed given
`hN` — see `eq_id_of_commutes_right` — and symmetrically `eq_id_of_commutes_left` drops `hR`;
with both `hL` and `hR`, `eq_id_of_commutes_center` needs only `C(L) ∩ Nuc(L) = {1}` and no
coincidence of nuclei.) -/
theorem eq_id_of_commutes (hN : nucleus L = {1}) (f : L → L)
    (hL : ∀ y x, f (y * x) = y * f x) (hR : ∀ y x, f (x * y) = f x * y) :
    ∀ x, f x = x :=
  eq_id_of_commutes_center (center_eq_singleton_of_nucleus hN) f hL hR

/-- If `Nuc(L) = {1}`, the centralizer of `{R_y : y ∈ L}` in `Equiv.Perm L` is trivial. -/
theorem centralizer_range_Rperm_eq_bot (hN : nucleus L = {1}) :
    Subgroup.centralizer (Set.range (Rperm : L → Equiv.Perm L)) = ⊥ := by
  refine eq_bot_iff.2 fun c hc => Equiv.Perm.ext ?_
  rw [Subgroup.mem_centralizer_iff] at hc
  exact eq_id_of_commutes_right hN c fun y x =>
    congrArg (fun f : Equiv.Perm L => f x) (hc (Rperm y) ⟨y, rfl⟩).symm

/-- If `Nuc(L) = {1}`, the centralizer of `{L_y : y ∈ L}` in `Equiv.Perm L` is trivial. -/
theorem centralizer_range_Lperm_eq_bot (hN : nucleus L = {1}) :
    Subgroup.centralizer (Set.range (Lperm : L → Equiv.Perm L)) = ⊥ := by
  refine eq_bot_iff.2 fun c hc => Equiv.Perm.ext ?_
  rw [Subgroup.mem_centralizer_iff] at hc
  exact eq_id_of_commutes_left hN c fun y x =>
    congrArg (fun f : Equiv.Perm L => f x) (hc (Lperm y) ⟨y, rfl⟩).symm

/-- If `L` has trivial center `C(L) ∩ Nuc(L) = {1}`, the centralizer of `mlt L` in
`Equiv.Perm L` is trivial. -/
theorem centralizer_mlt_eq_bot_of_center (hZ : commutant L ∩ nucleus L = {1}) :
    Subgroup.centralizer (mlt L : Set (Equiv.Perm L)) = ⊥ := by
  refine eq_bot_iff.2 fun c hc => Equiv.Perm.ext ?_
  rw [Subgroup.mem_centralizer_iff] at hc
  exact eq_id_of_commutes_center hZ c
    (fun y x => congrArg (fun f : Equiv.Perm L => f x)
      (hc (Lperm y) (Lperm_mem_mlt y)).symm)
    (fun y x => congrArg (fun f : Equiv.Perm L => f x)
      (hc (Rperm y) (Rperm_mem_mlt y)).symm)

/-- **Centralizer of `Mlt(L)` in `Sym(L)` is trivial** when `Nuc(L) = {1}`. -/
theorem centralizer_mlt_eq_bot (hN : nucleus L = {1}) :
    Subgroup.centralizer (mlt L : Set (Equiv.Perm L)) = ⊥ :=
  centralizer_mlt_eq_bot_of_center (center_eq_singleton_of_nucleus hN)

/-- `rc`-form of `centralizer_mlt_eq_bot_of_center`: under trivial center
`C(L) ∩ Nuc(L) = {1}`, any permutation of `L` fixed under conjugation by `mlt L` is `1`. -/
theorem eq_one_of_rc_mlt_eq_self_of_center (hZ : commutant L ∩ nucleus L = {1})
    {c : Equiv.Perm L} (hc : ∀ g ∈ mlt L, rc c g = c) : c = 1 := by
  have hmem : c ∈ Subgroup.centralizer (mlt L : Set (Equiv.Perm L)) :=
    Subgroup.mem_centralizer_iff.2 fun g hg => ((rc_eq_self_iff c g).1 (hc g hg)).symm
  rwa [centralizer_mlt_eq_bot_of_center hZ, Subgroup.mem_bot] at hmem

/-- `rc`-form of `centralizer_mlt_eq_bot`: when `Nuc(L) = {1}`, any permutation of `L` fixed
under conjugation by every element of `mlt L` is `1`.  (Only right translations, or only left
translations, are needed when `Nuc(L) = {1}`; see `centralizer_range_Rperm_eq_bot`.  For
transferring into an ambient group `𝔾` containing an isomorphic copy `G` of `mlt L` to obtain
`LoopInputs.center`, apply `center_of_embed_of_nucleus` (or `center_of_embed` with
`center_eq_singleton_of_nucleus hN`) to elements of `G`, using `t ∈ G` for `N ≤ G`.) -/
theorem eq_one_of_rc_mlt_eq_self (hN : nucleus L = {1}) {c : Equiv.Perm L}
    (hc : ∀ g ∈ mlt L, rc c g = c) : c = 1 :=
  eq_one_of_rc_mlt_eq_self_of_center (center_eq_singleton_of_nucleus hN) hc

/-- `Mlt(L)` has trivial center when `C(L) ∩ Nuc(L) = {1}`. -/
theorem center_mlt_eq_bot_of_center (hZ : commutant L ∩ nucleus L = {1}) :
    Subgroup.center (mlt L) = ⊥ := by
  refine eq_bot_iff.2 fun ⟨c, _⟩ hmem => Subtype.ext ?_
  rw [Subgroup.mem_center_iff] at hmem
  exact eq_one_of_rc_mlt_eq_self_of_center hZ fun g hg =>
    (rc_eq_self_iff c g).2 (congrArg Subtype.val (hmem ⟨g, hg⟩)).symm

/-- `Mlt(L)` has trivial center when `Nuc(L) = {1}`. -/
theorem center_mlt_eq_bot (hN : nucleus L = {1}) : Subgroup.center (mlt L) = ⊥ :=
  center_mlt_eq_bot_of_center (center_eq_singleton_of_nucleus hN)

/-- Parametric transfer discharging `LoopInputs.center` under trivial center
`hZ : commutant L ∩ nucleus L = {1}` for any injective homomorphism `φ : mlt L →* 𝔾` into an
ambient group `𝔾` (for `x ∈ φ.range`, which covers `x ∈ N` once `t ∈ φ.range`). -/
theorem center_of_embed {𝔾 : Type*} [Group 𝔾] {φ : mlt L →* 𝔾}
    (hφ : Function.Injective φ) (hZ : commutant L ∩ nucleus L = {1})
    {x : 𝔾} (hx : x ∈ φ.range) (hc : ∀ g ∈ φ.range, rc x g = x) : x = 1 := by
  obtain ⟨c, rfl⟩ := hx
  have hc' : c.val = 1 := eq_one_of_rc_mlt_eq_self_of_center hZ fun g hg => by
    have hmul : c * ⟨g, hg⟩ = ⟨g, hg⟩ * c := hφ <| by
      rw [map_mul, map_mul]
      exact (rc_eq_self_iff (φ c) (φ ⟨g, hg⟩)).1 (hc _ ⟨⟨g, hg⟩, rfl⟩)
    exact (rc_eq_self_iff c.val g).2 (congrArg Subtype.val hmul)
  rw [show c = 1 from Subtype.ext hc', map_one]

/-- Specialization of `center_of_embed` to trivial nucleus `hN : nucleus L = {1}`. -/
theorem center_of_embed_of_nucleus {𝔾 : Type*} [Group 𝔾] {φ : mlt L →* 𝔾}
    (hφ : Function.Injective φ) (hN : nucleus L = {1})
    {x : 𝔾} (hx : x ∈ φ.range) (hc : ∀ g ∈ φ.range, rc x g = x) : x = 1 :=
  center_of_embed hφ (center_eq_singleton_of_nucleus hN) hx hc

/-- An element `c` lies in the commutant iff `L_c = R_c`. -/
theorem Lperm_eq_Rperm_iff {c : L} : Lperm c = Rperm c ↔ c ∈ commutant L :=
  ⟨fun h x => congrArg (fun f : Equiv.Perm L => f x) h, fun h => Equiv.Perm.ext h⟩

end Centralizer

/-! ### Translation inverses and the inversion permutation `j` -/

section InversionPerm

variable {L : Type*} [MoufangLoop L]

theorem Lperm_inv (x : L) : (Lperm x)⁻¹ = Lperm (loopInv x) :=
  inv_eq_of_mul_eq_one_right (Equiv.Perm.ext fun y => mul_loopInv_cancel_left x y)

theorem Rperm_inv (x : L) : (Rperm x)⁻¹ = Rperm (loopInv x) :=
  inv_eq_of_mul_eq_one_right (Equiv.Perm.ext fun y => loopInv_mul_cancel_right y x)

/-- If `x⁻¹ = x`, then `L_x` is an involution (`L_x * L_x = 1`). -/
theorem Lperm_mul_self_of_loopInv_eq {x : L} (hx : loopInv x = x) :
    Lperm x * Lperm x = 1 := by
  calc Lperm x * Lperm x = Lperm x * Lperm (loopInv x) := by rw [hx]
    _ = Lperm x * (Lperm x)⁻¹ := by rw [Lperm_inv]
    _ = 1 := mul_inv_cancel _

/-- The inversion permutation `j : x ↦ x⁻¹` on a Moufang loop. -/
noncomputable def jperm : Equiv.Perm L :=
  Function.Involutive.toPerm loopInv loopInv_loopInv

theorem jperm_apply (x : L) : jperm x = loopInv x := rfl

theorem jperm_one : jperm (1 : L) = 1 := loopInv_one

theorem jperm_mul_self : (jperm : Equiv.Perm L) * jperm = 1 :=
  Equiv.Perm.ext loopInv_loopInv

theorem jperm_inv : (jperm : Equiv.Perm L)⁻¹ = jperm :=
  inv_eq_of_mul_eq_one_right jperm_mul_self

theorem rc_jperm (g : Equiv.Perm L) : rc g jperm = jperm * g * jperm := by
  rw [rc, jperm_inv]

theorem rc_jperm_eq_self_iff (g : Equiv.Perm L) :
    rc g jperm = g ↔ g * jperm = jperm * g :=
  rc_eq_self_iff g jperm

/-- `j L_x j = R_{x⁻¹}`. -/
theorem jperm_Lperm_jperm (x : L) : jperm * Lperm x * jperm = Rperm (loopInv x) :=
  Equiv.Perm.ext fun y => by
    change loopInv (x * loopInv y) = y * loopInv x
    rw [loopInv_mul_rev, loopInv_loopInv]

/-- `j R_x j = L_{x⁻¹}`. -/
theorem jperm_Rperm_jperm (x : L) : jperm * Rperm x * jperm = Lperm (loopInv x) :=
  Equiv.Perm.ext fun y => by
    change loopInv (loopInv y * x) = loopInv x * y
    rw [loopInv_mul_rev, loopInv_loopInv]

/-- **Proposition 5.2, proof:** `j L_x j = R_x⁻¹`. -/
theorem jperm_Lperm_jperm_inv (x : L) : jperm * Lperm x * jperm = (Rperm x)⁻¹ := by
  rw [jperm_Lperm_jperm, Rperm_inv]

/-- **Proposition 5.2, proof:** `j R_x j = L_x⁻¹`. -/
theorem jperm_Rperm_jperm_inv (x : L) : jperm * Rperm x * jperm = (Lperm x)⁻¹ := by
  rw [jperm_Rperm_jperm, Lperm_inv]

/-- **Proposition 5.2, proof:** `L_x^j = R_x⁻¹`. -/
theorem rc_Lperm_jperm (x : L) : rc (Lperm x) jperm = (Rperm x)⁻¹ := by
  rw [rc_jperm, jperm_Lperm_jperm_inv]

/-- **Proposition 5.2, proof:** `R_x^j = L_x⁻¹`. -/
theorem rc_Rperm_jperm (x : L) : rc (Rperm x) jperm = (Lperm x)⁻¹ := by
  rw [rc_jperm, jperm_Rperm_jperm_inv]

/-- For `c ∈ C(L)`, `L_c^j = L_c⁻¹` (Proposition 5.2, `t^σ = t⁻¹` once `σ` acts via `j`). -/
theorem rc_Lperm_jperm_of_mem_commutant {c : L} (hc : c ∈ commutant L) :
    rc (Lperm c) jperm = (Lperm c)⁻¹ := by
  rw [rc_Lperm_jperm, Lperm_eq_Rperm_iff.2 hc]

/-- Conjugation by `j` stabilizes `Mlt(L)`. -/
theorem rc_jperm_mem_mlt {g : Equiv.Perm L} (hg : g ∈ mlt L) : rc g jperm ∈ mlt L := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [rc_Lperm_jperm]; exact inv_mem (Rperm_mem_mlt a)
    · rw [rc_Rperm_jperm]; exact inv_mem (Lperm_mem_mlt a)
  | one => simp [rc]
  | mul a b _ _ ha hb => rw [rc_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [rc_inv]; exact inv_mem ha

end InversionPerm

/-- Conjugation by `j` bundled as an automorphism of `Mlt(L)`. -/
noncomputable def jpermAut (L : Type*) [MoufangLoop L] : MulAut (mlt L) :=
  { toFun := fun g => ⟨rc g.val jperm, rc_jperm_mem_mlt g.property⟩
    invFun := fun g => ⟨rc g.val jperm, rc_jperm_mem_mlt g.property⟩
    left_inv := fun g => Subtype.ext (by dsimp only; rw [rc_rc, jperm_mul_self]; simp [rc])
    right_inv := fun g => Subtype.ext (by dsimp only; rw [rc_rc, jperm_mul_self]; simp [rc])
    map_mul' := fun g h => Subtype.ext (rc_mul g.val h.val jperm) }

section InversionPermAut

variable {L : Type*} [MoufangLoop L]

theorem jpermAut_apply (g : mlt L) : (jpermAut L g).val = rc g.val jperm := rfl

theorem jpermAut_mul_self : jpermAut L * jpermAut L = 1 :=
  MulEquiv.ext fun g => Subtype.ext (by
    change rc (rc g.val jperm) jperm = g.val
    rw [rc_rc, jperm_mul_self]; simp [rc])

/-- **Proposition 5.2, proof (generator uniqueness for `σ`):** any element `σ` of an ambient
group `𝔾` whose right conjugation acts on the image of `mlt L` by `L_x^σ = R_x⁻¹` and
`R_x^σ = L_x⁻¹` agrees with `jpermAut L` on all of `mlt L`. -/
theorem rc_eq_jperm_of_gens {𝔾 : Type*} [Group 𝔾] (φ : mlt L →* 𝔾) {σ : 𝔾}
    (hL : ∀ x : L, rc (φ ⟨Lperm x, Lperm_mem_mlt x⟩) σ = (φ ⟨Rperm x, Rperm_mem_mlt x⟩)⁻¹)
    (hR : ∀ x : L, rc (φ ⟨Rperm x, Rperm_mem_mlt x⟩) σ = (φ ⟨Lperm x, Lperm_mem_mlt x⟩)⁻¹)
    (g : mlt L) : rc (φ g) σ = φ (jpermAut L g) := by
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hL a, ← map_inv]; exact congrArg φ (Subtype.ext (rc_Lperm_jperm a).symm)
    · rw [hR a, ← map_inv]; exact congrArg φ (Subtype.ext (rc_Rperm_jperm a).symm)
  | one => change rc (φ 1) σ = φ (jpermAut L 1); simp [rc]
  | mul a b ha hb iha ihb =>
    change rc (φ (⟨a, ha⟩ * ⟨b, hb⟩)) σ = φ (jpermAut L (⟨a, ha⟩ * ⟨b, hb⟩))
    rw [map_mul, rc_mul, iha, ihb, map_mul, map_mul]
  | inv a ha iha =>
    change rc (φ ⟨a, ha⟩⁻¹) σ = φ (jpermAut L ⟨a, ha⟩⁻¹)
    rw [map_inv, rc_inv, iha, map_inv, map_inv]

/-- If a permutation `f` commutes with `j`, then `f(1)⁻¹ = f(1)`. -/
theorem loopInv_apply_one_of_rc_jperm {f : Equiv.Perm L} (hf : rc f jperm = f) :
    loopInv (f 1) = f 1 := by
  have h := congrArg (fun g : Equiv.Perm L => g 1) ((rc_jperm_eq_self_iff f).1 hf).symm
  change loopInv (f 1) = f (loopInv 1) at h
  rwa [loopInv_one] at h

end InversionPermAut

/-! ### The block argument (`LoopInputs.fixed_σ`) -/

section BlockArgument

variable {L : Type*} [MoufangLoop L]

/-- Core of the block argument: if `V(1)` has odd `Nat.card` (hence is finite), `f ∈ V`
commutes with `j`, and `L_{f(1)}` normalizes `V` (equivalent to the one-sided hypothesis
`∀ v ∈ V, rc v (Lperm (f 1)) ∈ V` once `hfj` gives `(Lperm (f 1))² = 1`), then `f(1) = 1`. -/
theorem apply_one_eq_one_of_rc_jperm_of_Lperm {V : Subgroup (Equiv.Perm L)}
    (hodd : Odd (Nat.card (MulAction.orbit V (1 : L))))
    {f : Equiv.Perm L} (hfV : f ∈ V) (hfj : rc f jperm = f)
    (hnorm : ∀ v ∈ V, rc v (Lperm (f 1)) ∈ V) : f 1 = 1 := by
  by_contra hx
  set x : L := f 1
  have hxinv : loopInv x = x := loopInv_apply_one_of_rc_jperm hfj
  have hLx_inv : (Lperm x)⁻¹ = Lperm x := by rw [Lperm_inv, hxinv]
  have hLx_one : Lperm x 1 ∈ MulAction.orbit V (1 : L) :=
    ⟨⟨f, hfV⟩, by change f 1 = x * 1; rw [Loop.mul_one]⟩
  have hmap : Set.MapsTo (Lperm x) (MulAction.orbit V (1 : L)) (MulAction.orbit V (1 : L)) :=
    mapsTo_orbit_of_norm (by rwa [hLx_inv]) hLx_one
  let φ : MulAction.orbit V (1 : L) → MulAction.orbit V (1 : L) :=
    fun z => ⟨Lperm x z.val, hmap z.property⟩
  refine false_of_fixedPointFree_involution hodd (φ := φ) ?_ ?_
  · intro ⟨y, _⟩
    apply Subtype.ext
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
      congrArg (fun g : Equiv.Perm L => g y) (Lperm_mul_self_of_loopInv_eq hxinv)
  · intro ⟨y, _⟩ h
    exact Lperm_apply_ne_self hx y (congrArg Subtype.val h)

/-- **Proposition 5.2, proof (`V⁺` fixes `1`).**  If `V ≤ Equiv.Perm L` is normalized by
`mlt L` and its orbit `V(1)` has odd `Nat.card`, then every `f ∈ V` commuting with `jperm`
fixes `1`.  (`V` need not lie in `mlt L`, nor be abelian, elementary abelian, `jperm`-stable,
`ρ`-stable, or simple; no separate `[Finite L]` is required because `Odd` forces `V(1)`
finite.) -/
theorem apply_one_eq_one_of_rc_jperm {V : Subgroup (Equiv.Perm L)}
    (hodd : Odd (Nat.card (MulAction.orbit V (1 : L))))
    (hnorm : ∀ g ∈ mlt L, ∀ v ∈ V, rc v g ∈ V)
    {f : Equiv.Perm L} (hfV : f ∈ V) (hfj : rc f jperm = f) : f 1 = 1 :=
  apply_one_eq_one_of_rc_jperm_of_Lperm hodd hfV hfj
    (hnorm (Lperm (f 1)) (Lperm_mem_mlt (f 1)))

/-- **Proposition 5.2, proof (two-subgroup form with block `V(1)`).**  If `W ≤ V ≤ Equiv.Perm L`
are both normalized by `mlt L`, `V(1)` has odd `Nat.card`, and `W` is centralized by `jperm`,
then `W = ⊥`.  (`hnormV` is kept to mirror the draft's direct block-`V(1)` proof via
`apply_one_eq_one_of_rc_jperm`; for `W = ⊥` alone, `hnormW` and transitivity of `mlt L` already
force `Nat.card (MulAction.orbit W 1) ∣ Nat.card (MulAction.orbit V 1)`.) -/
theorem eq_bot_of_le_odd_card_orbit_of_rc_jperm {V W : Subgroup (Equiv.Perm L)}
    (hodd : Odd (Nat.card (MulAction.orbit V (1 : L))))
    (hnormV : ∀ g ∈ mlt L, ∀ v ∈ V, rc v g ∈ V)
    (hWV : W ≤ V) (hnormW : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_fix_one hnormW fun w hw =>
    apply_one_eq_one_of_rc_jperm hodd hnormV (hWV hw) (hj w hw)

/-- A subgroup `W ≤ Equiv.Perm L` normalized by `mlt L`, centralized by `jperm`, and with orbit
`W(1)` of odd `Nat.card` is trivial (using the block `W(1)` directly). -/
theorem eq_bot_of_odd_card_orbit_of_rc_jperm {W : Subgroup (Equiv.Perm L)}
    (hodd : Odd (Nat.card (MulAction.orbit W (1 : L))))
    (hnorm : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_le_odd_card_orbit_of_rc_jperm hodd hnorm le_rfl hnorm hj

/-- Only normalization by the left translations `L_y` is needed in
`eq_bot_of_odd_card_orbit_of_rc_jperm` (equivalent to the one-sided hypothesis
`∀ y, ∀ w ∈ W, rc w (Lperm y) ∈ W` since `(Lperm y)⁻¹ = Lperm (loopInv y)` in a Moufang
loop). -/
theorem eq_bot_of_odd_card_orbit_of_Lperm_of_rc_jperm {W : Subgroup (Equiv.Perm L)}
    (hodd : Odd (Nat.card (MulAction.orbit W (1 : L))))
    (hnorm : ∀ y : L, ∀ w ∈ W, rc w (Lperm y) ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_fix_one_of_Lperm hnorm fun w hw =>
    apply_one_eq_one_of_rc_jperm_of_Lperm hodd hw (hj w hw) (hnorm (w 1))

/-- A subgroup `W ≤ Equiv.Perm L` of odd `Nat.card` normalized by `mlt L` and centralized by
`jperm` is trivial. -/
theorem eq_bot_of_odd_card_of_rc_jperm {W : Subgroup (Equiv.Perm L)}
    (hW : Odd (Nat.card W))
    (hnorm : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_odd_card_orbit_of_rc_jperm (odd_card_orbit_of_odd_card hW 1) hnorm hj

/-- A `p`-subgroup `W ≤ Equiv.Perm L` (for any odd `p`, not necessarily prime) with finite
orbit `W(1)`, normalized by `mlt L` and centralized by `jperm`, is trivial. -/
theorem eq_bot_of_isPGroup_of_rc_jperm {p : ℕ} (hp : Odd p)
    {W : Subgroup (Equiv.Perm L)} [Finite (MulAction.orbit W (1 : L))]
    (hW : IsPGroup p W) (hnorm : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_odd_card_orbit_of_rc_jperm (odd_card_orbit_of_isPGroup hp hW 1) hnorm hj

/-- **Proposition 5.2, proof (`V⁺` block argument, behind `LoopInputs.fixed_σ`).**  Any
`3`-subgroup `W ≤ Equiv.Perm L` with finite orbit `W(1)` (automatic when `[Finite L]`),
normalized by `mlt L` and centralized by `jperm`, is trivial. -/
theorem eq_bot_of_isPGroup_three_of_rc_jperm {W : Subgroup (Equiv.Perm L)}
    [Finite (MulAction.orbit W (1 : L))] (hW : IsPGroup 3 W)
    (hnorm : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_isPGroup_of_rc_jperm (p := 3) (by decide) hW hnorm hj

/-- Two-subgroup `3`-group form matching `LoopInputs.fixed_σ`: if `N` is a `3`-subgroup of
`Equiv.Perm L` and `W ≤ N` has finite orbit `W(1)` (automatic when `[Finite L]`), is normalized
by `mlt L`, and is centralized by `jperm`, then `W = ⊥`.  (Uses the block `W(1)` directly, so
`N` need not be normalized by `mlt L`.) -/
theorem eq_bot_of_le_isPGroup_of_rc_jperm {N W : Subgroup (Equiv.Perm L)}
    [Finite (MulAction.orbit W (1 : L))] (hN : IsPGroup 3 N) (hWN : W ≤ N)
    (hnorm : ∀ g ∈ mlt L, ∀ w ∈ W, rc w g ∈ W)
    (hj : ∀ w ∈ W, rc w jperm = w) : W = ⊥ :=
  eq_bot_of_isPGroup_three_of_rc_jperm (hN.to_le hWN) hnorm hj

/-- Parametric transfer discharging `LoopInputs.fixed_σ` for a finite Moufang loop `[Finite L]`
and any injective homomorphism `φ : mlt L →* 𝔾` into an ambient group `𝔾` with an element `σ`
acting on `φ.range` by right conjugation intertwining `jpermAut L` (supplied from generator
equations by `rc_eq_jperm_of_gens`).  (`[Finite L]` and `hNG : N ≤ φ.range` are convenience
hypotheses matching `LoopInputs.fixed_σ` and `normalClosureIn_le`; the proof uses `hNG` via
`W ≤ N` only to pull elements of `W` back into `mlt L`, and requires only finiteness of the
pulled-back orbit `W₀(1)`.) -/
theorem fixed_σ_of_embed [Finite L] {𝔾 : Type*} [Group 𝔾] {φ : mlt L →* 𝔾}
    (hφ : Function.Injective φ) {σ : 𝔾} (hσ : ∀ g : mlt L, rc (φ g) σ = φ (jpermAut L g))
    {N W : Subgroup 𝔾} (hNG : N ≤ φ.range) (hN : IsPGroup 3 N) (hWN : W ≤ N)
    (hnorm : ∀ g ∈ φ.range, ∀ w ∈ W, rc w g ∈ W)
    (hWσ : ∀ w ∈ W, rc w σ = w) : W = ⊥ := by
  let W₀ : Subgroup (Equiv.Perm L) := (W.comap φ).map (mlt L).subtype
  have hW₀_p : IsPGroup 3 W₀ :=
    ((hN.to_le hWN).comap_of_injective φ hφ).map (mlt L).subtype
  have hW₀_bot : W₀ = ⊥ := eq_bot_of_isPGroup_three_of_rc_jperm hW₀_p
    (by
      rintro g hg _ ⟨w, hw, rfl⟩
      refine ⟨⟨rc w.val g, mul_mem (mul_mem (inv_mem hg) w.property) hg⟩, ?_, rfl⟩
      change φ (⟨g, hg⟩⁻¹ * w * ⟨g, hg⟩) ∈ W
      rw [map_mul, map_mul, map_inv]
      exact hnorm (φ ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩ (φ w) hw)
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact congrArg Subtype.val (hφ ((hσ w).symm.trans (hWσ (φ w) hw))))
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := hNG (hWN hx)
  have hw : w.val ∈ W₀ := ⟨w, hx, rfl⟩
  rw [hW₀_bot, Subgroup.mem_bot] at hw
  rw [show w = 1 from Subtype.ext hw, map_one]
  exact Subgroup.one_mem _

end BlockArgument

end Doro
