import DoroPilot.CoreTransfer
import DoroPilot.Quadratic

/-!
# Lemma 3.1 (label support)

> Let `Ω` be a right `G ⋊ S`-set, and let `F_ω` be subspaces of `V` with `F_ω h = F_{ω^h}`
> for every `h ∈ G ⋊ S`.  Suppose every label `ω` for which `v ∉ F_ω` is fixed by `S`.  Then
> every such label is also fixed by `G`.  This also holds after extending scalars in `V`.

As everywhere in this project, the ambient group `𝔾` plays the role of `G ⋊ S`.  A right
`G ⋊ S`-set is a set `Ω` with a right action of `𝔾` (`RightSet`); its elements are the
labels.  The subspaces `F_ω` are additive subgroups `L ω` of a module `W`.

`label_support` weakens the draft's hypotheses on the subspaces and on `v` to what the proof
uses:

* `x ∈ L ω ⟹ xh ∈ L (ω^h)` for `h ∈ G`, which the draft's `F_ω h = F_{ω^h}` implies;
* `v + vm + vm² = 0` for every `m ∈ M(G)`.

It needs no finiteness, no cyclicity, no `v ≠ 0`, and no characteristic hypothesis on `W`
(the identity for `m = 1` already gives `3v = 0`).  `quadratic_sum` derives the identity
from Lemma 2.1 for `v ∈ E(V)` in an admissible module of characteristic three, where
`v(m - 1)² = 0` is the same as `v + vm + vm² = 0`.  This gives the draft's lemma,
`label_support_of_admissible`.  The identity is linear in `v`, so it survives extension of
scalars: `label_support_baseChange` is the lemma's last sentence, for `K ⊗ V` with any
commutative `𝔽₃`-algebra `K` and the vector `1 ⊗ v`.

The proof follows the draft, but it unwinds the cosets of the stabilizer of `ω` in
`H = ⟨m, m^ρ, m^{ρ²}⟩` into three facts, and never forms `H`.  Fix a label `ω` with
`v ∉ L ω`, so `ω` is `S`-fixed, and fix `m ∈ M(G)`.

* `(α^h)^s = α^{h^s}` for every `h`, every `s ∈ S` and every `S`-fixed label `α`.
* Suppose `m` moves `ω`.  Then `α = ω^m` is not `S`-fixed.  Otherwise
  `ω^{m⁻¹} = ω^{m^σ} = α^σ = α`, so `ω^{m²} = ω`.  Then `α^{m^ρ} = (α^m)^ρ = ω` and
  `ω^{m^{ρ²}} = α^{ρ²} = α`, and `m m^ρ m^{ρ²} = 1` gives
  `ω = (α^{m^ρ})^{m^{ρ²}} = ω^{m^{ρ²}} = α`.
* Hence `ω^{m⁻¹} = (ω^m)^σ` is not `S`-fixed either.  So `v ∈ L(ω^m)` and
  `v ∈ L(ω^{m⁻¹})`, which give `vm² ∈ L(ω^m)`, `vm = -v - vm² ∈ L(ω^m)` and `v ∈ L ω`: a
  contradiction.

So every `m ∈ M(G)` fixes `ω`, and so do `m^ρ` and `m^{ρ²}`.  These generate `[G,S]`
(`commS_eq_closure_transl3`), which contains `G`.

Of the translations `m ∈ M(G) ⊆ G`, the orbit argument uses only `m^σ = m⁻¹` and
`m m^ρ m^{ρ²} = 1`.  The draft also uses that `H` is abelian, to make `H/H_ω` a group; the
unwound argument does not need it.  The generation of `[G,S]` by `M(G)`, `M(G)^ρ` and
`M(G)^{ρ²}` (GZ09, Lemma 2(iii) in the draft) is `commS_eq_closure_transl3`, whose proof
needs only that `G` is `S`-stable.
-/

namespace Doro

/-- A right action of `𝔾` on a set `Ω`: `act g ω` is the paper's `ω^g`.  With `𝔾` in the
role of `G ⋊ S`, a right `G ⋊ S`-set is a `RightSet 𝔾 Ω`. -/
structure RightSet (𝔾 Ω : Type*) [Group 𝔾] where
  act : 𝔾 → Ω → Ω
  act_one : ∀ ω, act 1 ω = ω
  act_mul : ∀ g h ω, act (g * h) ω = act h (act g ω)

variable {𝔾 : Type*} [Group 𝔾]

/-- **Lemma 3.1 (label support).**  Let `G = [G,S]` have triality, let `𝔾` act on the right
on a set `Ω` of labels and on a module `W`, and let `v ∈ W` satisfy `v + vm + vm² = 0` for
every `m ∈ M(G)`.  Let `L ω ≤ W` be additive subgroups with `L ω h ⊆ L (ω^h)` for `h ∈ G`.
If every label `ω` with `v ∉ L ω` is fixed by `S`, then every such label is fixed by `G`. -/
theorem label_support (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
    (hGS : G ≤ commS F G) {W : Type*} [AddCommGroup W] (R : RightRep 𝔾 W) (v : W)
    (hv : ∀ g ∈ G, v + R.act (tr F.σ g) v + R.act (tr F.σ g) (R.act (tr F.σ g) v) = 0)
    {Ω : Type*} (P : RightSet 𝔾 Ω) (L : Ω → AddSubgroup W)
    (hL : ∀ h ∈ G, ∀ ω, ∀ x ∈ L ω, R.act h x ∈ L (P.act h ω))
    (hS : ∀ ω, v ∉ L ω → P.act F.ρ ω = ω ∧ P.act F.σ ω = ω) :
    ∀ ω, v ∉ L ω → ∀ g ∈ G, P.act g ω = ω := by
  -- basic facts about the right action on `Ω`
  have inv_act : ∀ (g : 𝔾) (a : Ω), P.act g⁻¹ (P.act g a) = a := fun g a => by
    rw [← P.act_mul, mul_inv_cancel, P.act_one]
  have act_inv : ∀ (g : 𝔾) (a : Ω), P.act g (P.act g⁻¹ a) = a := fun g a => by
    rw [← P.act_mul, inv_mul_cancel, P.act_one]
  have fix_inv : ∀ (s : 𝔾) (a : Ω), P.act s a = a → P.act s⁻¹ a = a := fun s a h => by
    have e := inv_act s a
    rwa [h] at e
  -- (a) the conjugation formula `(α^h)^s = α^{h^s}`, for `α` fixed by `s`
  have hconj : ∀ (s h : 𝔾) (a : Ω), P.act s a = a → P.act (rc h s) a = P.act s (P.act h a) :=
    fun s h a hs => by simp only [rc, P.act_mul, fix_inv s a hs]
  have hσσ : ∀ a : Ω, P.act F.σ (P.act F.σ a) = a := fun a => by
    rw [← P.act_mul, F.σ_sq, P.act_one]
  intro ω hω
  obtain ⟨hρ, hσ⟩ := hS ω hω
  have hρρ : P.act (F.ρ * F.ρ) ω = ω := by rw [P.act_mul, hρ, hρ]
  -- (b) the key claim, for an abstract translation `m`
  have key : ∀ m ∈ G, rc m F.σ = m⁻¹ → m * rc m F.ρ * rc m (F.ρ * F.ρ) = 1 →
      v + R.act m v + R.act m (R.act m v) = 0 → P.act m ω = ω := by
    intro m hmG hmσ htri hvm
    by_contra hX
    have hminv : P.act m⁻¹ ω = P.act F.σ (P.act m ω) := by
      rw [← hmσ, hconj F.σ m ω hσ]
    -- (b1) `ω^m` is not `S`-fixed
    have b1 : ¬ (P.act F.ρ (P.act m ω) = P.act m ω ∧ P.act F.σ (P.act m ω) = P.act m ω) := by
      rintro ⟨hXρ, hXσ⟩
      have e0 : P.act m⁻¹ ω = P.act m ω := hminv.trans hXσ
      have e1 : P.act m (P.act m ω) = ω := by rw [← e0, act_inv]
      -- `α = ω^m` is `ρ`-fixed, so `α^{m^ρ} = (α^m)^ρ = ω^ρ = ω`
      have e2 : P.act (rc m F.ρ) (P.act m ω) = ω := by
        rw [hconj F.ρ m _ hXρ, e1, hρ]
      have e3 : P.act (rc m (F.ρ * F.ρ)) ω = P.act m ω := by
        rw [hconj (F.ρ * F.ρ) m ω hρρ, P.act_mul, hXρ, hXρ]
      have e4 := P.act_mul (m * rc m F.ρ) (rc m (F.ρ * F.ρ)) ω
      rw [htri, P.act_one, P.act_mul m (rc m F.ρ) ω, e2, e3] at e4
      exact hX e4.symm
    -- (b2) `ω^{m⁻¹}` is not `S`-fixed
    have b2 : ¬ (P.act F.ρ (P.act m⁻¹ ω) = P.act m⁻¹ ω ∧
        P.act F.σ (P.act m⁻¹ ω) = P.act m⁻¹ ω) := by
      rintro ⟨hYρ, hYσ⟩
      rw [hminv, hσσ] at hYσ
      rw [hminv, ← hYσ] at hYρ
      exact b1 ⟨hYρ, hYσ.symm⟩
    -- (b3) `v` lies in `L (ω^m)` and in `L (ω^{m⁻¹})`
    have hvX : v ∈ L (P.act m ω) := by
      by_contra h
      exact b1 (hS _ h)
    have hvY : v ∈ L (P.act m⁻¹ ω) := by
      by_contra h
      exact b2 (hS _ h)
    have h1 : R.act (m * m) v ∈ L (P.act m ω) := by
      have e := hL (m * m) (G.mul_mem hmG hmG) _ v hvY
      rwa [← P.act_mul, inv_mul_cancel_left] at e
    have h2 : R.act m v ∈ L (P.act m ω) := by
      have e : R.act m v = -v - R.act (m * m) v := by
        rw [R.act_mul]
        calc R.act m v = (v + R.act m v + R.act m (R.act m v)) - v - R.act m (R.act m v) := by
              abel
          _ = -v - R.act m (R.act m v) := by rw [hvm]; abel
      rw [e]
      exact sub_mem (neg_mem hvX) h1
    have e := hL m⁻¹ (G.inv_mem hmG) _ _ h2
    rw [R.act_inv_act, inv_act] at e
    exact hω e
  have key' : ∀ x ∈ G, P.act (tr F.σ x) ω = ω := fun x hx =>
    key (tr F.σ x) (G.mul_mem (G.inv_mem hx) (hG.conj_σ x hx)) (tr_conj_σ F x) (hG.tri x hx)
      (hv x hx)
  -- (c) the stabilizer of `ω` contains `transl3 F G`, hence `commS F G`, which contains `G`
  have hT : ∀ y ∈ transl3 F G, P.act y ω = ω := by
    rintro y ⟨x, hx, rfl | rfl | rfl⟩
    · exact key' x hx
    · rw [hconj F.ρ _ ω hρ, key' x hx, hρ]
    · rw [hconj (F.ρ * F.ρ) _ ω hρρ, key' x hx, hρρ]
  let Stab : Subgroup 𝔾 :=
    { carrier := {h | P.act h ω = ω}
      mul_mem' := fun {a b} ha hb => by
        change P.act (a * b) ω = ω
        rw [P.act_mul, ha, hb]
      one_mem' := P.act_one ω
      inv_mem' := fun {a} ha => fix_inv a ω ha }
  have hle : commS F G ≤ Stab := by
    rw [commS_eq_closure_transl3 F G hG, Subgroup.closure_le]
    exact fun y hy => hT y hy
  intro g hg
  exact hle (hGS hg)

/-- For `v ∈ E(V)` (`vρ = v`, `vσ = -v`) in a module of characteristic three that is
admissible over `G`, `v + vm + vm² = 0` for every `m ∈ M(G)`.  Lemma 2.1 (`quadratic`) gives
`v(m - 1)² = 0`, which is the same identity in characteristic three. -/
theorem quadratic_sum (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) {V : Type*}
    [AddCommGroup V] (R : RightRep 𝔾 V) (h3 : Char3 V) (hadm : Admissible R F G) {v : V}
    (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v) :
    ∀ g ∈ G, v + R.act (tr F.σ g) v + R.act (tr F.σ g) (R.act (tr F.σ g) v) = 0 := by
  intro g hg
  obtain ⟨-, -, hq⟩ := quadratic R F G hG h3 hadm v hvρ hvσ hg
  rw [map_sub] at hq
  -- `hq : vm² - vm = vm - v`, so `v + vm + vm² = 3(vm) = 0`
  calc v + R.act (tr F.σ g) v + R.act (tr F.σ g) (R.act (tr F.σ g) v)
      = (R.act (tr F.σ g) (R.act (tr F.σ g) v) - R.act (tr F.σ g) v) -
          (R.act (tr F.σ g) v - v) +
          (R.act (tr F.σ g) v + R.act (tr F.σ g) v + R.act (tr F.σ g) v) := by abel
    _ = 0 := by
      rw [hq, sub_self, zero_add]
      exact h3 _

/-- **Lemma 3.1** in the draft's setting: `v ∈ E(V)` (`vρ = v`, `vσ = -v`) in a module of
characteristic three that is admissible over `G`.  Then `v + vm + vm² = 0` for `m ∈ M(G)`
(`quadratic_sum`), and `label_support` applies. -/
theorem label_support_of_admissible (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
    (hGS : G ≤ commS F G) {V : Type*} [AddCommGroup V] (R : RightRep 𝔾 V) (h3 : Char3 V)
    (hadm : Admissible R F G) {v : V} (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v)
    {Ω : Type*} (P : RightSet 𝔾 Ω) (L : Ω → AddSubgroup V)
    (hL : ∀ h ∈ G, ∀ ω, ∀ x ∈ L ω, R.act h x ∈ L (P.act h ω))
    (hS : ∀ ω, v ∉ L ω → P.act F.ρ ω = ω ∧ P.act F.σ ω = ω) :
    ∀ ω, v ∉ L ω → ∀ g ∈ G, P.act g ω = ω :=
  label_support F G hG hGS R v (quadratic_sum F G hG R h3 hadm hvρ hvσ) P L hL hS

section BaseChange

open TensorProduct

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- The extension of scalars `K ⊗ V` of a right representation on an `𝔽₃`-module `V`, for a
commutative `𝔽₃`-algebra `K`: `g` acts by `1 ⊗ g`. -/
noncomputable def RightRep.baseChange (R : RightRep 𝔾 V) (K : Type*) [CommRing K]
    [Algebra (ZMod 3) K] : RightRep 𝔾 (K ⊗[ZMod 3] V) where
  act g := (((R.act g).toZModLinearMap 3).baseChange K).toAddMonoidHom
  act_one x := by
    have h : (R.act 1).toZModLinearMap 3 = LinearMap.id := by
      ext y; simp [R.act_one]
    simp [h]
  act_mul g h x := by
    have e : (R.act (g * h)).toZModLinearMap 3 =
        ((R.act h).toZModLinearMap 3).comp ((R.act g).toZModLinearMap 3) := by
      ext y; simp [R.act_mul]
    simp [e, LinearMap.baseChange_comp]

theorem RightRep.baseChange_tmul (R : RightRep 𝔾 V) (K : Type*) [CommRing K]
    [Algebra (ZMod 3) K] (g : 𝔾) (c : K) (x : V) :
    (R.baseChange K).act g (c ⊗ₜ x) = c ⊗ₜ R.act g x := rfl

/-- **Lemma 3.1, last sentence**: the lemma holds after extending scalars.  Let `K` be a
commutative `𝔽₃`-algebra, such as `𝔽̄₃`, and let `L ω` be additive subgroups of `K ⊗ V`, for
instance `K`-subspaces.  Then `v` becomes `1 ⊗ v`.  The identity `v + vm + vm² = 0` passes
to `1 ⊗ v`, and `label_support` applies. -/
theorem label_support_baseChange (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
    (hGS : G ≤ commS F G) (R : RightRep 𝔾 V) (hadm : Admissible R F G) {v : V}
    (hvρ : R.act F.ρ v = v) (hvσ : R.act F.σ v = -v) (K : Type*) [CommRing K]
    [Algebra (ZMod 3) K] {Ω : Type*} (P : RightSet 𝔾 Ω) (L : Ω → AddSubgroup (K ⊗[ZMod 3] V))
    (hL : ∀ h ∈ G, ∀ ω, ∀ x ∈ L ω, (R.baseChange K).act h x ∈ L (P.act h ω))
    (hS : ∀ ω, (1 : K) ⊗ₜ[ZMod 3] v ∉ L ω → P.act F.ρ ω = ω ∧ P.act F.σ ω = ω) :
    ∀ ω, (1 : K) ⊗ₜ[ZMod 3] v ∉ L ω → ∀ g ∈ G, P.act g ω = ω := by
  have h3 : Char3 V := fun x => by
    have h : ((3 : ℕ) : ZMod 3) • x = 0 := by rw [ZMod.natCast_self, zero_smul]
    rw [Nat.cast_smul_eq_nsmul] at h
    rw [← h, succ_nsmul, two_nsmul]
  have hv := quadratic_sum F G hG R h3 hadm hvρ hvσ
  refine label_support F G hG hGS (R.baseChange K) ((1 : K) ⊗ₜ[ZMod 3] v) (fun g hg => ?_) P L
    hL hS
  simp only [RightRep.baseChange_tmul]
  rw [← tmul_add, ← tmul_add, hv g hg, tmul_zero]

end BaseChange

end Doro
