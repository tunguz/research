import DoroPilot.Constituents
import DoroPilot.Coordinates

/-!
# Section 6: the passage to the coordinate model, assuming Theorem 3.4

> The quotient `J = Γ/Γ₀` has the coordinate model of Lemma 6.1.  Indeed, take a combined
> composition series of `X`.  In each factor with nontrivial ordinary action, Theorem 4.7
> gives three simple ordinary summands.  Label them `U₀, U₀ρ, U₀ρ²`, choosing `U₀`
> stabilized by `σ`.  Then `σ` is the identity on `U₀`.  Let `Y₀` be the direct sum of the
> summands `U₀` over all such factors, and put `Y₁ = Y₀ρ` and `Y₂ = Y₀ρ²`.  The kernel of
> `Γ` on `Y₀ ⊕ Y₁ ⊕ Y₂` is `Γ₀`, because the remaining factors have trivial ordinary
> action.  Write `α₀ : Γ → GL(Y₀)` for the action on `Y₀`, and let `K` be its image. ...
> This gives an injective homomorphism `J → K³`,
> `γΓ₀ ↦ (α₀(γ), α₀(γ^{ρ⁻¹}), α₀(γ^{ρ⁻²}))`, which projects onto each copy of `K`.  Under
> it, `ρ` cyclically permutes the coordinates.  ...  `σ` fixes coordinate `0` and
> interchanges coordinates `1` and `2`.  ...  The generation condition `J = [J, S₃]`
> descends from `Γ = [Γ, S]`.  If all ordinary factors are trivial, this construction gives
> `J = K = 1`.
>
> Write `D_i` for the copy of `K'` in coordinate `i`, where `i = 0, 1, 2`.  For a simple
> `kΓ`-module `W`, define its *support* to be the set of `i` for which `D_i` acts
> nontrivially on `W`, using its action through `J`.  All ordinary constituents of `X` have
> support of size at most one, since each individual summand in the construction uses only
> its own coordinate.

## Equivariant coordinate maps and supports

A homomorphism `Φ : G → K³` is an *equivariant coordinate map* (`CoordMap`) if `ρ` permutes
the coordinates cyclically, `σ` fixes coordinate `0` and swaps `1` and `2`, and `Φ` projects
onto `K`.  Then `J = Φ(G)` satisfies the hypotheses of Lemma 6.1 when `G = [G, S]`
(`CoordMap.coordModel`), so `coord_mem_iff`, `coord_commutator` and `coord_two` apply to it.

The support of a simple module is defined through its kernel, given as a predicate `k` on
the ambient group (`KerSQ R Z₁ Z₂` for a constituent `Z₂/Z₁`).  `D_i` acts trivially
(`DTriv`) when every `γ ∈ G` with `Φ(γ) = c` in coordinate `i` and `1` elsewhere, for some
`c ∈ K'`, lies in the kernel.  This uses the preimage of `D_i` in `G`, so no hypothesis that
the action factors through `J` is needed.  When `ker Φ` acts trivially, `D_i` lies in `J`
(Lemma 6.1, as `G = [G, S]`) and this is the action of `D_i` through `J`.  For the
coordinate map of `X` below, `ker Φ = Γ₀` (`coordMap_ker`, assuming Theorem 3.4), which acts
trivially on every constituent of `X`, and, when `G` acts faithfully on `X`, on every
constituent of every finite module of characteristic three, for the ambient group
(`coordMap_ker_kerSQ`) or for `G` alone (`coordMap_ker_kerSQ_rep`).  When `ker Φ` acts
nontrivially, it lies in the preimage of every `D_i` and the support is `{0, 1, 2}`.

## The coordinate map of `X`

We replace the draft's `K`, the image of the action on `Y₀`, by a group that needs no `Y₀`
(a direct sum of summands of different factors of a composition series).  Let `N₀ ≤ G`
(`sigmaKer`) be the common kernel of the constituents of `X` on which `σ` acts trivially,
`K = G/N₀`, and `α₀ : G → K` the quotient map.  Using only these constituents gives
`α₀(γ^σ) = α₀(γ)` (`mk_rc_σ`), the counterpart of "`σ` is the identity on the `Γ`-stable
space `Y₀`".  Every `U₀` above is such a constituent, so `N₀` lies in the kernel of the
action on `Y₀`.  (Conversely, Jordan–Hölder and the kernel and orbit assertions of
Theorem 4.7 make the two kernels equal, so the two choices of `K` are isomorphic; this is
neither proved nor needed.)
The coordinate map `coordMap` is `γ ↦ (α₀(γ), α₀(γ^{ρ⁻¹}), α₀(γ^{ρ⁻²}))`.  It is a
`CoordMap` (`coordMap_isCoordMap`), so its image `J` satisfies the hypotheses of Lemma 6.1.
No case split is needed: if every constituent of `X` is trivial, then `N₀ = G`, so `K = 1`
and `J = 1` (`sigmaKer_eq_top`, `coordMap_range_eq_bot`).

The kernel and support statements use the orbit assertions of Theorem 4.7
(`firstlayer_orbit`, through `orbit_coords`), hence Theorem 3.4 (`Q0`);
`coordMap_isCoordMap`, `CoordMap.coordModel`, `sigmaKer_eq_top` and `coordMap_range_eq_bot`
do not.  The kernel of `coordMap` is `Γ₀` (`coordMap_ker`), so `γΓ₀ ↦ Φ(γ)` is an
isomorphism `G/Γ₀ ≅ J` (`coordMapRangeEquiv`, `coordMapRangeEquiv_mk`), and every
constituent of `X` has support of size at most one (`support_le_one`).  `coordinate_model`
collects these facts.
-/

namespace Doro

/-! ### Equivariant coordinate maps -/

section CoordMaps

variable {𝔾 : Type*} [Group 𝔾] {K : Type*} [Group K]

/-- **An equivariant coordinate map** `Φ : G → K³`: `ρ` permutes the coordinates cyclically
(`Φ(γ^ρ) = (x₂, x₀, x₁)` for `Φ(γ) = (x₀, x₁, x₂)`), `σ` fixes coordinate `0` and swaps
coordinates `1` and `2`, and `Φ` projects onto `K` in coordinate `0`. -/
structure CoordMap (F : S3Frame 𝔾) (G : Subgroup 𝔾) (Φ : G →* (Fin 3 → K)) : Prop where
  conj_ρ : ∀ (g : 𝔾) (hg : g ∈ G) (hg' : rc g F.ρ ∈ G),
    Φ ⟨rc g F.ρ, hg'⟩ = fun i => Φ ⟨g, hg⟩ (i + 2)
  conj_σ : ∀ (g : 𝔾) (hg : g ∈ G) (hg' : rc g F.σ ∈ G),
    Φ ⟨rc g F.σ, hg'⟩ = fun i => Φ ⟨g, hg⟩ (-i)
  surj : ∀ k : K, ∃ γ : G, Φ γ 0 = k

variable {F : S3Frame 𝔾} {G : Subgroup 𝔾} {Φ : G →* (Fin 3 → K)}

theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem fin3_add_two_add_two : ∀ t : Fin 3, t + 2 + 2 = t + 1 := by decide

theorem fin3_sub_one_sub_two : ∀ i : Fin 3, i - 1 - 2 = i := by decide

theorem mulSingle_comp_add (j a : Fin 3) (c : K) :
    (fun t => (Pi.mulSingle j c : Fin 3 → K) (t + a)) = (Pi.mulSingle (j - a) c : Fin 3 → K) := by
  funext t
  simp only [Pi.mulSingle_apply, eq_sub_iff_add_eq]

theorem mulSingle_comp_neg (j : Fin 3) (c : K) :
    (fun t => (Pi.mulSingle j c : Fin 3 → K) (-t)) = (Pi.mulSingle (-j) c : Fin 3 → K) := by
  funext t
  simp only [Pi.mulSingle_apply, neg_eq_iff_eq_neg]

namespace CoordMap

variable (hΦ : CoordMap F G Φ) (hG : IsTriality F G)
include hΦ hG

theorem apply_ρ (γ : G) : Φ ⟨rc γ F.ρ, hG.conj_ρ γ γ.property⟩ = fun t => Φ γ (t + 2) :=
  hΦ.conj_ρ γ γ.property _

theorem apply_ρρ (γ : G) : Φ ⟨rc γ (F.ρ * F.ρ), hG.conj_ρρ γ.property⟩ = fun t => Φ γ (t + 1) := by
  have e : (⟨rc γ (F.ρ * F.ρ), hG.conj_ρρ γ.property⟩ : G) =
      ⟨rc (⟨rc γ F.ρ, hG.conj_ρ γ γ.property⟩ : G) F.ρ, hG.conj_ρ _ (hG.conj_ρ γ γ.property)⟩ :=
    Subtype.ext (rc_rc _ _ _).symm
  rw [e, hΦ.apply_ρ hG, hΦ.apply_ρ hG]
  funext t
  exact congrArg (Φ γ) (fin3_add_two_add_two t)

theorem apply_σ (γ : G) : Φ ⟨rc γ F.σ, hG.conj_σ γ γ.property⟩ = fun t => Φ γ (-t) :=
  hΦ.conj_σ γ γ.property _

/-- **Lemma 6.1's hypotheses for `J = Φ(G)`** when `G = [G, S]`: `J` projects onto each
coordinate, is invariant under all coordinate permutations (generated by the cycle from `ρ`
and the reflection from `σ`), and is generated by the elements `x⁻¹ x^π`, since
`Φ(g⁻¹ g^s) = Φ(g)⁻¹ Φ(g)^{π_s}`. -/
theorem coordModel (hGS : G ≤ commS F G) : CoordModel Φ.range := by
  have hshift : ∀ x ∈ Φ.range, (fun t => x (t + 2)) ∈ Φ.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨_, hΦ.apply_ρ hG γ⟩
  have hneg : ∀ x ∈ Φ.range, (fun t => x (-t)) ∈ Φ.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨_, hΦ.apply_σ hG γ⟩
  have htrans : ∀ x ∈ Φ.range, ∀ a : Fin 3, (fun t => x (t + a)) ∈ Φ.range := by
    intro x hx a
    rcases fin3_cases a with rfl | rfl | rfl
    · simpa only [add_zero] using hx
    · have e : (fun t => x (t + 1)) = fun t => (fun s => x (s + 2)) (t + 2) :=
        funext fun t => congrArg x (fin3_add_two_add_two t).symm
      rw [e]
      exact hshift _ (hshift x hx)
    · exact hshift x hx
  have hswap : ∀ x ∈ Φ.range, ∀ a b : Fin 3, a ≠ b →
      perm3 (Equiv.swap a b) x ∈ Φ.range := by
    intro x hx a b hab
    have e : perm3 (Equiv.swap a b) x = fun t => (fun s => x (-s)) (t + -(a + b)) := by
      funext t
      change x (Equiv.swap a b t) = x (-(t + -(a + b)))
      congr 1
      have key : ∀ a b t : Fin 3, a ≠ b → Equiv.swap a b t = -(t + -(a + b)) := by decide
      exact key a b t hab
    rw [e]
    exact htrans _ (hneg x hx) _
  refine ⟨fun i k => ?_, fun π x hx => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := hΦ.surj k
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨Φ γ, ⟨γ, rfl⟩, hγ⟩
    · exact ⟨_, ⟨_, rfl⟩, by rw [hΦ.apply_ρ hG]; exact hγ⟩
    · refine ⟨_, ⟨⟨rc (⟨rc γ F.ρ, hG.conj_ρ γ γ.property⟩ : G) F.ρ,
        hG.conj_ρ _ (hG.conj_ρ γ γ.property)⟩, rfl⟩, ?_⟩
      rw [hΦ.apply_ρ hG, hΦ.apply_ρ hG]
      exact hγ
  · induction π using Equiv.Perm.swap_induction_on generalizing x with
    | one => exact hx
    | swap_mul f a b hab ih =>
      exact ih _ (hswap x hx a b hab)
  · -- generation, from `G = [G, S]`
    set T : Set (Fin 3 → K) :=
      {y | ∃ x ∈ Φ.range, ∃ π : Equiv.Perm (Fin 3), y = x⁻¹ * perm3 π x} with hT
    -- `Φ(g^s)` is a coordinate permutation of `Φ(g)`
    have hperm : ∀ (g : 𝔾) (hg : g ∈ G) (s : 𝔾), s ∈ S3elts F → ∃ h' : rc g s ∈ G,
        ∃ π : Equiv.Perm (Fin 3), Φ ⟨rc g s, h'⟩ = perm3 π (Φ ⟨g, hg⟩) := by
      intro g hg s hs
      let Q : 𝔾 → Prop := fun h => ∃ h' : h ∈ G, ∃ π : Equiv.Perm (Fin 3),
        Φ ⟨h, h'⟩ = perm3 π (Φ ⟨g, hg⟩)
      have hQρ : ∀ h, Q h → Q (rc h F.ρ) := by
        rintro h ⟨h', π, hπ⟩
        refine ⟨hG.conj_ρ h h', (Equiv.addRight 2).trans π, ?_⟩
        rw [hΦ.conj_ρ h h', hπ]
        rfl
      have hQσ : ∀ h, Q h → Q (rc h F.σ) := by
        rintro h ⟨h', π, hπ⟩
        refine ⟨hG.conj_σ h h', (Equiv.neg (Fin 3)).trans π, ?_⟩
        rw [hΦ.conj_σ h h', hπ]
        rfl
      have hQg : Q g := ⟨hg, 1, rfl⟩
      simp only [S3elts, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [rc] using hQg
      · exact hQρ _ hQg
      · rw [← rc_rc]; exact hQρ _ (hQρ _ hQg)
      · exact hQσ _ hQg
      · rw [← rc_rc]; exact hQσ _ (hQρ _ hQg)
      · rw [← rc_rc, ← rc_rc]; exact hQσ _ (hQρ _ (hQρ _ hQg))
    have key : ∀ x (hx : x ∈ commS F G), ∃ hxG : x ∈ G, Φ ⟨x, hxG⟩ ∈ Subgroup.closure T := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨g, hg, s, hs, rfl⟩ := hx
        obtain ⟨h', π, hπ⟩ := hperm g hg s hs
        refine ⟨G.mul_mem (G.inv_mem hg) h', Subgroup.subset_closure ⟨Φ ⟨g, hg⟩, ⟨_, rfl⟩, π, ?_⟩⟩
        change Φ (⟨g, hg⟩⁻¹ * ⟨rc g s, h'⟩) = _
        rw [map_mul, map_inv, hπ]
      | one =>
        refine ⟨G.one_mem, ?_⟩
        rw [show (⟨1, G.one_mem⟩ : G) = 1 from rfl, map_one]
        exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy =>
        obtain ⟨hxG, hx'⟩ := ihx
        obtain ⟨hyG, hy'⟩ := ihy
        refine ⟨G.mul_mem hxG hyG, ?_⟩
        change Φ (⟨x, hxG⟩ * ⟨y, hyG⟩) ∈ _
        rw [map_mul]
        exact Subgroup.mul_mem _ hx' hy'
      | inv x _ ih =>
        obtain ⟨hxG, hx'⟩ := ih
        refine ⟨G.inv_mem hxG, ?_⟩
        change Φ (⟨x, hxG⟩⁻¹) ∈ _
        rw [map_inv]
        exact Subgroup.inv_mem _ hx'
    rintro _ ⟨γ, rfl⟩
    obtain ⟨_, h⟩ := key γ (hGS γ.property)
    exact h

end CoordMap

/-! ### Supports -/

/-- **`D_i` acts trivially**, for a kernel predicate `k` on the ambient group: every `γ ∈ G`
with `Φ(γ) = c` in coordinate `i` and `1` elsewhere, for some `c ∈ K'`, satisfies `k`.  (`D_i`
is the copy of `K'` in coordinate `i`; we use its preimage in `G`.) -/
def DTriv (Φ : G →* (Fin 3 → K)) (k : 𝔾 → Prop) (i : Fin 3) : Prop :=
  ∀ γ : G, (∃ c ∈ commutator K, Φ γ = Pi.mulSingle i c) → k γ

open Classical in
/-- **The support** of a kernel predicate: the coordinates `i` whose `D_i` acts
nontrivially. -/
noncomputable def support (Φ : G →* (Fin 3 → K)) (k : 𝔾 → Prop) : Finset (Fin 3) :=
  Finset.univ.filter fun i => ¬ DTriv Φ k i

theorem mem_support {k : 𝔾 → Prop} {i : Fin 3} : i ∈ support Φ k ↔ ¬ DTriv Φ k i := by
  simp [support]

theorem dTriv_congr {k k' : 𝔾 → Prop} (h : ∀ g ∈ G, k g ↔ k' g) (i : Fin 3) :
    DTriv Φ k i ↔ DTriv Φ k' i :=
  forall_congr' fun γ => imp_congr_right fun _ => h γ γ.property

theorem support_congr {k k' : 𝔾 → Prop} (h : ∀ g ∈ G, k g ↔ k' g) :
    support Φ k = support Φ k' := by
  ext i
  rw [mem_support, mem_support, dTriv_congr h]

/-- **Twisting by `ρ` shifts supports by `+1`**: if `k' g ↔ k (g^{ρ⁻¹})` (the kernel of `Mρ`
for the kernel `k` of `M`), then `D_i` is trivial for `k'` iff `D_{i-1}` is trivial for
`k`. -/
theorem dTriv_twist_ρ (hΦ : CoordMap F G Φ) (hG : IsTriality F G) {k k' : 𝔾 → Prop}
    (hk : ∀ g ∈ G, k' g ↔ k (rc g (F.ρ * F.ρ))) (i : Fin 3) :
    DTriv Φ k' i ↔ DTriv Φ k (i - 1) := by
  constructor
  · rintro h δ ⟨c, hc, hδ⟩
    have hγ : Φ ⟨rc δ F.ρ, hG.conj_ρ δ δ.property⟩ = Pi.mulSingle i c := by
      rw [hΦ.apply_ρ hG, hδ, mulSingle_comp_add, fin3_sub_one_sub_two]
    have hk' := (hk _ (hG.conj_ρ δ δ.property)).1 (h _ ⟨c, hc, hγ⟩)
    have e : rc (rc (δ : 𝔾) F.ρ) (F.ρ * F.ρ) = δ := by
      rw [rc_rc, F.ρρρ']; simp [rc]
    rwa [e] at hk'
  · rintro h γ ⟨c, hc, hγ⟩
    refine (hk γ γ.property).2 (h ⟨rc γ (F.ρ * F.ρ), hG.conj_ρρ γ.property⟩ ⟨c, hc, ?_⟩)
    rw [hΦ.apply_ρρ hG, hγ, mulSingle_comp_add]

/-- **Twisting by `σ` negates supports**: if `k' g ↔ k (g^σ)` (the kernel of `Mσ` for the
kernel `k` of `M`), then `D_i` is trivial for `k'` iff `D_{-i}` is trivial for `k`. -/
theorem dTriv_twist_σ (hΦ : CoordMap F G Φ) (hG : IsTriality F G) {k k' : 𝔾 → Prop}
    (hk : ∀ g ∈ G, k' g ↔ k (rc g F.σ)) (i : Fin 3) :
    DTriv Φ k' i ↔ DTriv Φ k (-i) := by
  constructor
  · rintro h δ ⟨c, hc, hδ⟩
    have hγ : Φ ⟨rc δ F.σ, hG.conj_σ δ δ.property⟩ = Pi.mulSingle i c := by
      rw [hΦ.apply_σ hG, hδ, mulSingle_comp_neg, neg_neg]
    have hk' := (hk _ (hG.conj_σ δ δ.property)).1 (h _ ⟨c, hc, hγ⟩)
    have e : rc (rc (δ : 𝔾) F.σ) F.σ = δ := by
      rw [rc_rc, F.σσ']; simp [rc]
    rwa [e] at hk'
  · rintro h γ ⟨c, hc, hγ⟩
    refine (hk γ γ.property).2 (h ⟨rc γ F.σ, hG.conj_σ γ γ.property⟩ ⟨c, hc, ?_⟩)
    rw [hΦ.apply_σ hG, hγ, mulSingle_comp_neg]

/-- A set of two coordinates is the complement of a single coordinate. -/
theorem exists_of_card_two {s : Finset (Fin 3)} (h : s.card = 2) :
    ∃ l, l ∉ s ∧ ∀ j, j ≠ l → j ∈ s := by
  have hc : sᶜ.card = 1 := by simp [Finset.card_compl, h]
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 hc
  refine ⟨l, ?_, fun j hj => ?_⟩
  · have : l ∈ sᶜ := by rw [hl]; exact Finset.mem_singleton_self l
    exact Finset.mem_compl.1 this
  · by_contra hjs
    have : j ∈ sᶜ := Finset.mem_compl.2 hjs
    rw [hl, Finset.mem_singleton] at this
    exact hj this

end CoordMaps

/-! ### Kernels of twisted submodules -/

section Twist

variable {𝔾 U : Type*} [Group 𝔾] [AddCommGroup U] {R : RightRep 𝔾 U} {G : Subgroup 𝔾}

/-- `g` fixes `Ma` pointwise iff `g^{a⁻¹} = a g a⁻¹` fixes `M` pointwise. -/
theorem fix_twist (a : nrm G) (M : Submodule (opRing R G) U) (g : 𝔾) :
    (∀ x ∈ twist a M, R.act g x = x) ↔ ∀ x ∈ M, R.act (rc g (a : 𝔾)⁻¹) x = x := by
  have e : ∀ w, R.act g (R.act (a : 𝔾) w) = R.act (a : 𝔾) (R.act (rc g (a : 𝔾)⁻¹) w) := by
    intro w
    rw [← R.act_mul, ← R.act_mul]
    congr 1
    simp only [rc, inv_inv]; group
  constructor
  · intro h w hw
    have h1 := h _ (act_mem_twist a hw)
    rw [e] at h1
    have h2 := congrArg (R.act (a : 𝔾)⁻¹) h1
    rwa [R.act_inv_act, R.act_inv_act] at h2
  · rintro h _ ⟨w, hw, rfl⟩
    rw [e, h w hw]

end Twist

/-! ### The coordinate map of `X` -/

section Passage

variable {𝔾 V : Type*} [Group 𝔾] [AddCommGroup V] {R : RightRep 𝔾 V} {F : S3Frame 𝔾}
  {G : Subgroup 𝔾}

/-- The kernel of a `G`-stable subquotient is normalized by `G`. -/
theorem kerSQ_conj {Z₁ Z₂ : AddSubgroup V} (h₁ : GStable R G Z₁) (h₂ : GStable R G Z₂)
    {g n : 𝔾} (hg : g ∈ G) (hn : KerSQ R Z₁ Z₂ n) : KerSQ R Z₁ Z₂ (g * n * g⁻¹) := by
  intro y hy
  have e : R.act (g * n * g⁻¹) y - y = R.act g⁻¹ (R.act n (R.act g y) - R.act g y) := by
    rw [map_sub, R.act_inv_act, R.act_mul, R.act_mul]
  rw [e]
  exact h₁ _ (G.inv_mem hg) _ (hn _ (h₂ g hg y hy))

/-- If `σ` acts trivially on `Z₂/Z₁`, then `γ` and `γ^σ` act alike there, since
`(yγ)σ = (yσ)γ^σ`. -/
theorem kerSQ_tr_of_kerSQ_σ {Z₁ Z₂ : AddSubgroup V} (h₁ : GStable R G Z₁)
    (h₂ : GStable R G Z₂) (hle : Z₁ ≤ Z₂) (hσ : KerSQ R Z₁ Z₂ F.σ) {γ : 𝔾} (hγ : γ ∈ G) :
    KerSQ R Z₁ Z₂ (γ⁻¹ * rc γ F.σ) := by
  intro y hy
  have hy' : R.act γ⁻¹ y ∈ Z₂ := h₂ _ (G.inv_mem hγ) y hy
  have hd1 : R.act F.σ (R.act γ⁻¹ y) - R.act γ⁻¹ y ∈ Z₁ := hσ _ hy'
  have hy1 : R.act F.σ (R.act γ⁻¹ y) ∈ Z₂ := by
    have := Z₂.add_mem (hle hd1) hy'
    rwa [sub_add_cancel] at this
  have hd3 := hσ _ (h₂ γ hγ _ hy1)
  have hd2 : R.act γ (R.act F.σ (R.act γ⁻¹ y)) - y ∈ Z₁ := by
    have := h₁ γ hγ _ hd1
    rwa [map_sub, R.act_act_inv] at this
  have e : R.act (γ⁻¹ * rc γ F.σ) y = R.act F.σ (R.act γ (R.act F.σ (R.act γ⁻¹ y))) := by
    simp only [rc, F.σ_inv, R.act_mul]
  rw [e]
  have := Z₁.add_mem hd3 hd2
  rwa [sub_add_sub_cancel] at this

variable (R F G)

/-- **`N₀`**: the elements of `G` acting trivially on every constituent of `V` on which `σ`
acts trivially (the name refers to these constituents).  It is a subgroup of `G`, and it
contains `Γ₀`, which is a subgroup of the ambient group (`coordMap_eq_one_of_mem`). -/
def sigmaKer : Subgroup G where
  carrier := {γ | ∀ Z₁ Z₂ : AddSubgroup V, SimpleSQ R G Z₁ Z₂ → KerSQ R Z₁ Z₂ F.σ →
    KerSQ R Z₁ Z₂ γ}
  mul_mem' := fun {a b} ha hb Z₁ Z₂ hs hσ =>
    ((kerSub hs.st₁ hs.st₂).mul_mem ⟨a.property, ha Z₁ Z₂ hs hσ⟩ ⟨b.property, hb Z₁ Z₂ hs hσ⟩).2
  one_mem' := fun _ _ hs _ => (kerSub hs.st₁ hs.st₂).one_mem.2
  inv_mem' := fun {a} ha Z₁ Z₂ hs hσ =>
    ((kerSub hs.st₁ hs.st₂).inv_mem ⟨a.property, ha Z₁ Z₂ hs hσ⟩).2

instance sigmaKer_normal : (sigmaKer R F G).Normal where
  conj_mem _ hn g Z₁ Z₂ hs hσ := kerSQ_conj hs.st₁ hs.st₂ g.property (hn Z₁ Z₂ hs hσ)

/-- Conjugation by `t` as an endomorphism of `G`, for `t` normalizing `G`. -/
def conjHom (t : 𝔾) (ht : ∀ g ∈ G, rc g t ∈ G) : G →* G where
  toFun γ := ⟨rc γ t, ht γ γ.property⟩
  map_one' := Subtype.ext (by simp [rc])
  map_mul' γ δ := Subtype.ext (rc_mul _ _ _)

/-- **The coordinate map of `V`**, `γ ↦ (α₀(γ), α₀(γ^{ρ⁻¹}), α₀(γ^{ρ⁻²}))` with
`α₀ : G → K = G/N₀` the quotient map (`ρ⁻¹ = ρ²` and `ρ⁻² = ρ`). -/
def coordMap (hG : IsTriality F G) : G →* (Fin 3 → G ⧸ sigmaKer R F G) :=
  MonoidHom.pi fun i => (QuotientGroup.mk' (sigmaKer R F G)).comp
    (![MonoidHom.id G, conjHom G (F.ρ * F.ρ) (fun _ hg => hG.conj_ρρ hg),
      conjHom G F.ρ hG.conj_ρ] i)

variable {R F G} (hG : IsTriality F G)

theorem coordMap_zero (γ : G) : coordMap R F G hG γ 0 = (γ : G ⧸ sigmaKer R F G) := rfl

theorem coordMap_one (γ : G) : coordMap R F G hG γ 1 =
    ((⟨rc γ (F.ρ * F.ρ), hG.conj_ρρ γ.property⟩ : G) : G ⧸ sigmaKer R F G) := rfl

theorem coordMap_two (γ : G) : coordMap R F G hG γ 2 =
    ((⟨rc γ F.ρ, hG.conj_ρ γ γ.property⟩ : G) : G ⧸ sigmaKer R F G) := rfl

/-- `α₀(γ^σ) = α₀(γ)`: `σ` acts trivially on the constituents defining `N₀`. -/
theorem mk_rc_σ (γ : G) :
    ((⟨rc γ F.σ, hG.conj_σ γ γ.property⟩ : G) : G ⧸ sigmaKer R F G) = (γ : G ⧸ sigmaKer R F G) :=
  (QuotientGroup.eq.2 fun _ _ hs hσ =>
    kerSQ_tr_of_kerSQ_σ hs.st₁ hs.st₂ hs.le hσ γ.property).symm

theorem mk_congr {γ δ : G} (h : (γ : 𝔾) = δ) :
    (γ : G ⧸ sigmaKer R F G) = (δ : G ⧸ sigmaKer R F G) := by
  rw [Subtype.ext h]

/-- **The coordinate map is equivariant** and projects onto `K`. -/
theorem coordMap_isCoordMap : CoordMap F G (coordMap R F G hG) where
  conj_ρ g hg hg' := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rfl
    · rw [show (1 : Fin 3) + 2 = 0 from rfl, coordMap_one, coordMap_zero]
      apply mk_congr
      change rc (rc g F.ρ) (F.ρ * F.ρ) = g
      rw [rc_rc, F.ρρρ']; simp [rc]
    · rw [show (2 : Fin 3) + 2 = 1 from rfl, coordMap_two, coordMap_one]
      exact mk_congr (rc_rc _ _ _)
  conj_σ g hg hg' := by
    funext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [show -(0 : Fin 3) = 0 from rfl, coordMap_zero, coordMap_zero]
      exact mk_rc_σ hG ⟨g, hg⟩
    · rw [show -(1 : Fin 3) = 2 from rfl, coordMap_one, coordMap_two]
      have hρg : rc g F.ρ ∈ G := hG.conj_ρ g hg
      rw [← mk_rc_σ hG ⟨rc g F.ρ, hρg⟩]
      apply mk_congr
      change rc (rc g F.σ) (F.ρ * F.ρ) = rc (rc g F.ρ) F.σ
      rw [rc_rc, rc_rc, show F.σ * (F.ρ * F.ρ) = F.ρ * F.σ by s3_simp F]
    · rw [show -(2 : Fin 3) = 1 from rfl, coordMap_two, coordMap_one]
      rw [← mk_rc_σ hG ⟨rc g (F.ρ * F.ρ), hG.conj_ρρ hg⟩]
      apply mk_congr
      change rc (rc g F.σ) F.ρ = rc (rc g (F.ρ * F.ρ)) F.σ
      rw [rc_rc, rc_rc, show F.σ * F.ρ = F.ρ * F.ρ * F.σ by s3_simp F]
  surj k := by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective k
    exact ⟨γ, rfl⟩

/-- Elements of `Γ₀` lie in the kernel of the coordinate map. -/
theorem coordMap_eq_one_of_mem {γ : G} (hγ : (γ : 𝔾) ∈ constKer R G) :
    coordMap R F G hG γ = 1 := by
  have hN : ∀ δ : G, (δ : 𝔾) ∈ constKer R G → (δ : G ⧸ sigmaKer R F G) = 1 :=
    fun δ hδ => (QuotientGroup.eq_one_iff δ).2 fun Z₁ Z₂ hs _ => hδ.2 Z₁ Z₂ hs
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact hN γ hγ
  · refine hN _ ?_
    change rc (γ : 𝔾) (F.ρ * F.ρ) ∈ constKer R G
    rw [← rc_rc]
    exact constKer_conj_ρ hG (constKer_conj_ρ hG hγ)
  · exact hN _ (constKer_conj_ρ hG hγ)

/-- If every constituent of `V` is trivial, then `N₀ = G`, so `K = 1` (draft: "If all ordinary
factors are trivial, this construction gives `J = K = 1`"). -/
theorem sigmaKer_eq_top
    (htriv : ∀ Z₁ Z₂ : AddSubgroup V, SimpleSQ R G Z₁ Z₂ → ∀ g ∈ G, KerSQ R Z₁ Z₂ g) :
    sigmaKer R F G = ⊤ :=
  eq_top_iff.2 fun γ _ Z₁ Z₂ hs _ => htriv Z₁ Z₂ hs γ γ.property

/-- If every constituent of `V` is trivial, then `J = 1`. -/
theorem coordMap_range_eq_bot
    (htriv : ∀ Z₁ Z₂ : AddSubgroup V, SimpleSQ R G Z₁ Z₂ → ∀ g ∈ G, KerSQ R Z₁ Z₂ g) :
    (coordMap R F G hG).range = ⊥ := by
  have : Subsingleton (G ⧸ sigmaKer R F G) := by
    rw [sigmaKer_eq_top (F := F) htriv]
    exact QuotientGroup.subsingleton_quotient_top
  rw [eq_bot_iff]
  rintro x -
  rw [Subgroup.mem_bot]
  funext i
  exact Subsingleton.elim _ _

end Passage

/-! ### The orbit of `U₀` in a combined-simple factor, in coordinates -/

section Orbit

variable (hQ0 : Q0) {𝔾 V : Type} [Group 𝔾] [AddCommGroup V] [Finite V]
  (R : RightRep 𝔾 V) (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hGfin : (G : Set 𝔾).Finite)
  (hG : IsTriality F G) (hGS : G ≤ commS F G)
  (hgen : Subgroup.closure ((G : Set 𝔾) ∪ {F.ρ, F.σ}) = ⊤)
  (h3 : Char3 V) (hadm : Admissible R F G)

include hQ0 hGfin hGS hgen h3 hadm in
/-- **The summands `U₀, U₀ρ, U₀ρ²` in coordinates**, assuming Theorem 3.4 (`Q0`).  In a
combined-simple factor `W/Y` of `X` with nontrivial action, Theorem 4.7 gives the isotypic
components `U₀, U₀ρ, U₀ρ²`.  The `i`-th coordinate of `γ` is trivial iff `γ^{ρ⁻ⁱ} ∈ N₀`,
which makes `γ` act trivially on the `i`-th component: `U₀` is a constituent on which `σ`
acts trivially (`simpleSQ_preSQ`), and `fix_twist` handles `U₀ρ` and `U₀ρ²`.  Of Theorem 4.7
only this is used: the components are `U₀, U₀ρ, U₀ρ²` and sum to `W/Y`, `U₀` is simple, and
`σ` fixes it pointwise. -/
theorem orbit_coords {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    {Y W : AddSubgroup V} (hY : R.Stable Y) (hW : R.Stable W) (hYW : Y ≤ W)
    (hmax : ∀ Z : AddSubgroup V, R.Stable Z → Y ≤ Z → Z < W → Z = Y)
    (hnt : ∃ g ∈ G, ∃ y ∈ W, R.act g y - y ∉ Y) :
    ∃ U₀ : Submodule (opRing (subquot R Y hY W hW) G) (SQ Y W),
      isotypicComponents (opRing (subquot R Y hY W hW) G) (SQ Y W) =
        {U₀, twist (ρN F G hG) U₀, twist (ρN F G hG) (twist (ρN F G hG) U₀)} ∧
      U₀ ⊔ twist (ρN F G hG) U₀ ⊔ twist (ρN F G hG) (twist (ρN F G hG) U₀) = ⊤ ∧
      ∀ γ : G,
        (coordMap R F G hG γ 0 = 1 → ∀ x ∈ U₀, (subquot R Y hY W hW).act γ x = x) ∧
        (coordMap R F G hG γ 1 = 1 →
          ∀ x ∈ twist (ρN F G hG) U₀, (subquot R Y hY W hW).act γ x = x) ∧
        (coordMap R F G hG γ 2 = 1 →
          ∀ x ∈ twist (ρN F G hG) (twist (ρN F G hG) U₀), (subquot R Y hY W hW).act γ x = x) := by
  obtain ⟨U₀, hIC, -, -, -, htop, -, hσfix, -, -, hU₀s, -, -⟩ :=
    firstlayer_orbit hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc hY hW hYW hmax hnt
  have hsU : SimpleSQ R G (preSQ Y W ⊥) (preSQ Y W U₀.toAddSubgroup) :=
    simpleSQ_preSQ hYW (simpleSQ_bot_of_isSimpleModule hU₀s)
  have hk : ∀ g, KerSQ R (preSQ Y W ⊥) (preSQ Y W U₀.toAddSubgroup) g ↔
      ∀ x ∈ U₀, (subquot R Y hY W hW).act g x = x :=
    fun g => (kerSQ_preSQ_iff R hY hW g).trans (kerSQ_bot_iff _ g)
  have hσ : KerSQ R (preSQ Y W ⊥) (preSQ Y W U₀.toAddSubgroup) F.σ := (hk _).2 hσfix
  -- `α₀(δ) = 1` makes `δ` act trivially on `U₀`
  have h0 : ∀ δ : G, (δ : G ⧸ sigmaKer R F G) = 1 →
      ∀ x ∈ U₀, (subquot R Y hY W hW).act δ x = x := by
    intro δ hδ
    exact (hk δ).1 (((QuotientGroup.eq_one_iff δ).1 hδ) _ _ hsU hσ)
  refine ⟨U₀, hIC, htop, fun γ => ⟨h0 γ, fun h1 => ?_, fun h2 => ?_⟩⟩
  · rw [fix_twist]
    change ∀ x ∈ U₀, (subquot R Y hY W hW).act (rc (γ : 𝔾) F.ρ⁻¹) x = x
    rw [F.ρ_inv]
    exact h0 _ h1
  · rw [fix_twist, fix_twist]
    change ∀ x ∈ U₀, (subquot R Y hY W hW).act (rc (rc (γ : 𝔾) F.ρ⁻¹) F.ρ⁻¹) x = x
    have e : rc (rc (γ : 𝔾) F.ρ⁻¹) F.ρ⁻¹ = rc (γ : 𝔾) F.ρ := by
      rw [rc_rc, F.ρ_inv, show F.ρ * F.ρ * (F.ρ * F.ρ) = F.ρ by s3_simp F]
    rw [e]
    exact h0 _ h2

include hQ0 hGfin hGS hgen h3 hadm in
/-- **An element has trivial coordinates iff it lies in `Γ₀`**, assuming Theorem 3.4
(`Q0`).  An element with trivial coordinates acts trivially on `U₀, U₀ρ, U₀ρ²` in every
combined-simple factor with nontrivial action (`orbit_coords`), hence on these factors, hence
on every constituent (`exists_combined_container`).  The converse is
`coordMap_eq_one_of_mem`. -/
theorem coordMap_eq_one_iff {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤) (γ : G) :
    coordMap R F G hG γ = 1 ↔ (γ : 𝔾) ∈ constKer R G := by
  refine ⟨fun h => ⟨γ.property, fun Z₁ Z₂ hs => ?_⟩, coordMap_eq_one_of_mem hG⟩
  obtain ⟨Y, W, hY, hW, hYW, hmax, Z₁', Z₂', hs', hYZ, hZW, hk⟩ :=
    exists_combined_container hs
  refine (hk γ γ.property).1 ?_
  -- it suffices that `γ` acts trivially on `W/Y`
  suffices hWY : ∀ y ∈ W, R.act γ y - y ∈ Y from fun y hy => hYZ (hWY y (hZW hy))
  by_cases hnt : ∃ g ∈ G, ∃ y ∈ W, R.act g y - y ∉ Y
  · obtain ⟨U₀, -, htop, hfix⟩ := orbit_coords hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ
      hcyc hY hW hYW.le hmax hnt
    obtain ⟨f0, f1, f2⟩ := hfix γ
    have hall : ∀ x ∈ U₀ ⊔ twist (ρN F G hG) U₀ ⊔ twist (ρN F G hG) (twist (ρN F G hG) U₀),
        (subquot R Y hY W hW).act γ x = x := by
      intro x hx
      obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
      rw [map_add, map_add, f0 (congrFun h 0) a ha, f1 (congrFun h 1) b hb,
        f2 (congrFun h 2) c hc]
    rw [htop] at hall
    intro y hy
    exact subquot_trivial R hY hW (fun z => hall z Submodule.mem_top) hy
  · push Not at hnt
    exact hnt γ γ.property

include hQ0 hGfin hGS hgen h3 hadm in
/-- **The kernel of the coordinate map is `Γ₀`** (draft: "an injective homomorphism
`J → K³`"), assuming Theorem 3.4 (`Q0`). -/
theorem coordMap_ker {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤) :
    (coordMap R F G hG).ker = (constKer R G).subgroupOf G := by
  ext γ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  exact coordMap_eq_one_iff hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc γ

include hQ0 hGfin hGS hgen h3 hadm in
/-- **`J = Γ/Γ₀`**: the image of the coordinate map is isomorphic to `G/Γ₀`, assuming
Theorem 3.4 (`Q0`). -/
noncomputable def coordMapRangeEquiv {v : V} (hvρ : R.act F.ρ v = v)
    (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤) :
    G ⧸ (constKer R G).subgroupOf G ≃* (coordMap R F G hG).range :=
  (QuotientGroup.quotientMulEquivOfEq
    (coordMap_ker hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

include hQ0 hGfin hGS hgen h3 hadm in
/-- `coordMapRangeEquiv` is the map `γΓ₀ ↦ Φ(γ)` induced by the coordinate map, assuming
Theorem 3.4 (`Q0`). -/
@[simp] theorem coordMapRangeEquiv_mk {v : V} (hvρ : R.act F.ρ v = v)
    (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤) (γ : G) :
    ((coordMapRangeEquiv hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc
      (γ : G ⧸ (constKer R G).subgroupOf G) : (coordMap R F G hG).range) :
        Fin 3 → G ⧸ sigmaKer R F G) = coordMap R F G hG γ :=
  rfl

include hQ0 hGfin hGS hgen h3 hadm in
/-- **`Γ₀` acts trivially on constituents of every degree** (draft: "This includes
constituents from every degree"), assuming Theorem 3.4 (`Q0`).  If `G` acts faithfully on
`X`, then `ker coordMap = Γ₀` is a normal `3`-subgroup (`constKer_threeGroup`), so it acts
trivially on every constituent of every finite module of characteristic three for the ambient
group (`constKer_kerSQ`); `coordMap_ker_kerSQ_rep` treats modules for `G` alone.  For such
constituents the action factors through `J`, and `support` (defined through preimages of the
`D_i`) is the draft's support computed in `J`. -/
theorem coordMap_ker_kerSQ {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    (hfaith : ∀ g ∈ G, (∀ x, R.act g x = x) → g = 1)
    {V' : Type*} [AddCommGroup V'] [Finite V'] (R' : RightRep 𝔾 V') (h3' : Char3 V')
    {Z₁ Z₂ : AddSubgroup V'} (hs : SimpleSQ R' G Z₁ Z₂) :
    ∀ γ ∈ (coordMap R F G hG).ker, KerSQ R' Z₁ Z₂ γ := fun γ hγ =>
  constKer_kerSQ h3 hfaith R' h3' hs γ
    ((coordMap_eq_one_iff hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc γ).1 hγ)

include hQ0 hGfin hGS hgen h3 hadm in
/-- **`Γ₀ = ker coordMap` acts trivially on every constituent of every finite module of
characteristic three for `G` alone**, when `G` acts faithfully on `X` (draft: "Hence `Γ₀`
acts trivially on every such module", that is, on every simple `kΓ`-module), assuming
Theorem 3.4 (`Q0`): `coordMap_ker_kerSQ` for a module of `G` rather than of the ambient
group, such as a tensor product of two ordinary constituents (`constKer_kerSQ_rep`). -/
theorem coordMap_ker_kerSQ_rep {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    (hfaith : ∀ g ∈ G, (∀ x, R.act g x = x) → g = 1)
    {M : Type*} [AddCommGroup M] [Finite M] (RM : RightRep G M) (h3M : Char3 M)
    {Z₁ Z₂ : AddSubgroup M} (hs : SimpleSQ RM ⊤ Z₁ Z₂) :
    ∀ γ ∈ (coordMap R F G hG).ker, KerSQ RM Z₁ Z₂ γ := fun γ hγ =>
  constKer_kerSQ_rep h3 hfaith RM h3M hs γ
    ((coordMap_eq_one_iff hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc γ).1 hγ)

include hQ0 hGfin hGS hgen h3 hadm in
/-- **Every constituent of `X` has support of size at most one**, assuming Theorem 3.4
(`Q0`).  Pass the constituent to a simple submodule `N` of a combined-simple factor `W/Y`
(`exists_combined_container`, `simpleSQ_imgSQ`, `exists_simple_of_simpleSQ`).  If `G` acts
trivially on `W/Y`, the support is empty.  Otherwise `N` lies in its isotypic component, one
of `U₀, U₀ρ, U₀ρ²`, say the `m`-th, and every `D_j` with `j ≠ m` has trivial `m`-th
coordinate, so it acts trivially on that component (`orbit_coords`). -/
theorem support_le_one {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤)
    {Z₁ Z₂ : AddSubgroup V} (hs : SimpleSQ R G Z₁ Z₂) :
    (support (coordMap R F G hG) (KerSQ R Z₁ Z₂)).card ≤ 1 := by
  obtain ⟨Y, W, hY, hW, hYW, hmax, Z₁', Z₂', hs', hYZ, hZW, hk⟩ :=
    exists_combined_container hs
  rw [support_congr fun g hg => (hk g hg).symm]
  by_cases hnt : ∃ g ∈ G, ∃ y ∈ W, R.act g y - y ∉ Y
  · obtain ⟨U₀, hIC, -, hfix⟩ := orbit_coords hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ
      hcyc hY hW hYW.le hmax hnt
    set RU := subquot R Y hY W hW
    have hsU := simpleSQ_imgSQ (hY := hY) (hW := hW) (G := G) hYZ hZW hs'
    have hsimple := subquot_simple R hY hW F G hgen hYW.le hmax
    have : IsSemisimpleModule (opRing RU G) (SQ Y W) :=
      isSemisimpleModule_of_combinedSimple F hG hsimple
    obtain ⟨N, hNs, -, hNk⟩ := exists_simple_of_simpleSQ hsU
    -- `N` lies in one of the three components, whose coordinate `m` controls it
    have hC : isotypicComponent (opRing RU G) (SQ Y W) N ∈
        isotypicComponents (opRing RU G) (SQ Y W) := ⟨N, hNs, rfl⟩
    rw [hIC] at hC
    obtain ⟨m, T, hNT, hT⟩ : ∃ (m : Fin 3) (T : Submodule (opRing RU G) (SQ Y W)), N ≤ T ∧
        ∀ γ : G, coordMap R F G hG γ m = 1 → ∀ x ∈ T, RU.act γ x = x := by
      have hle := N.le_isotypicComponent (R := opRing RU G)
      rcases hC with h | h | h <;> rw [h] at hle
      · exact ⟨0, _, hle, fun γ => (hfix γ).1⟩
      · exact ⟨1, _, hle, fun γ => (hfix γ).2.1⟩
      · exact ⟨2, _, hle, fun γ => (hfix γ).2.2⟩
    refine (Finset.card_le_card (t := {m}) fun j hj => ?_).trans (Finset.card_singleton m).le
    rw [Finset.mem_singleton]
    by_contra hjm
    refine (mem_support.1 hj) fun γ ⟨c, _, hγ⟩ => ?_
    have hγm : coordMap R F G hG γ m = 1 := by
      rw [hγ]; simp [Ne.symm hjm]
    have hfixN : ∀ x ∈ N, RU.act γ x = x := fun x hx => hT γ hγm x (hNT hx)
    exact (kerSQ_imgSQ_iff R hY hW hYZ hs'.le hZW γ).1 ((hNk γ γ.property).2 hfixN)
  · push Not at hnt
    have hall : ∀ i, DTriv (coordMap R F G hG) (KerSQ R Z₁' Z₂') i :=
      fun i γ _ y hy => hYZ (hnt γ γ.property y (hZW hy))
    have h0 : support (coordMap R F G hG) (KerSQ R Z₁' Z₂') = ∅ := by
      ext i
      simp only [mem_support, Finset.notMem_empty, iff_false, not_not]
      exact hall i
    rw [h0, Finset.card_empty]
    exact zero_le_one

include hQ0 hGfin hGS hgen h3 hadm in
/-- **The passage to the coordinate model** (§6, from "The quotient `J = Γ/Γ₀` has the
coordinate model of Lemma 6.1" to the bound on supports), assuming Theorem 3.4 (`Q0`),
for a cyclic marked admissible module `X = vkG`: the coordinate map `G → K³` is equivariant
and projects onto `K` (`CoordMap`), its image `J ≅ G/Γ₀` satisfies the hypotheses of
Lemma 6.1 (`CoordModel`), its kernel is `Γ₀`, and every constituent of `X` has support of
size at most one. -/
theorem coordinate_model {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    (hcyc : AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤) :
    CoordMap F G (coordMap R F G hG) ∧ CoordModel (coordMap R F G hG).range ∧
      (coordMap R F G hG).ker = (constKer R G).subgroupOf G ∧
      ∀ Z₁ Z₂ : AddSubgroup V, SimpleSQ R G Z₁ Z₂ →
        (support (coordMap R F G hG) (KerSQ R Z₁ Z₂)).card ≤ 1 :=
  ⟨coordMap_isCoordMap hG, (coordMap_isCoordMap hG).coordModel hG hGS,
    coordMap_ker hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc,
    fun _ _ hs => support_le_one hQ0 R F G hGfin hG hGS hgen h3 hadm hvρ hvσ hcyc hs⟩

end Orbit

end Doro
