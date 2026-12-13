import DoroPilot.Section
import DoroPilot.Quadratic
import DoroPilot.Generation

/-!
# Lemma 4.1 (simple marked modules), assuming Theorem 3.4

> **Lemma 4.1.**  If `U` is combined-simple and admissible and `E(U) ≠ 0`, then `G` acts
> trivially and `U` is the sign line for `S`.
>
> *Proof.*  The `kG`-span of a nonzero `u ∈ E(U)` is combined-invariant, so `U = ukG`.  Pass
> to the faithful image of `G`.  Its normal `3`-core has a nonzero fixed space in
> characteristic three.  This space is combined-invariant, so the `3`-core fixes `U`
> pointwise and is trivial.  Theorem 3.4 makes the faithful image trivial.  The line `ku`
> is now the whole module.

This module uses Theorem 3.4 as the local hypothesis `Q0`. The faithful-image reduction
and the proof from the moving triality classification are in `FaithfulQ0.lean` and
`ClassifiedQ0.lean`. Here we state it in *kernel form*:
instead of "`O₃(G) = 1` for the faithful image" we assume that every normal `S`-stable
subgroup `P ≤ G` acting as a `3`-group acts trivially, and we conclude that `G` acts
trivially.  This follows from Theorem 3.4 applied to the faithful image `G/N`
(`admissible_descend` shows that `V` stays admissible there; the preimage of `O₃(G/N)` is
such a `P`, since `O₃` is characteristic, hence `S`-stable).
-/

namespace Doro

/-- **Theorem 3.4 (Q0)**, in kernel form, as a proposition used by the first-layer arguments. -/
def Q0 : Prop :=
  ∀ (𝔾 V : Type) [Group 𝔾] [AddCommGroup V] [Finite V] (R : RightRep 𝔾 V) (F : S3Frame 𝔾)
    (G : Subgroup 𝔾), (G : Set 𝔾).Finite → IsTriality F G → G ≤ commS F G → Char3 V →
    Admissible R F G →
    ∀ v : V, v ≠ 0 → R.act F.ρ v = v → R.act F.σ v = -v →
    AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤ →
    (∀ P : Subgroup 𝔾, P ≤ G → (∀ g ∈ G, ∀ p ∈ P, rc p g ∈ P) →
      (∀ p ∈ P, rc p F.ρ ∈ P) → (∀ p ∈ P, rc p F.σ ∈ P) →
      (∀ p ∈ P, ∃ n : ℕ, ∀ x, R.act (p ^ (3 ^ n)) x = x) →
      ∀ p ∈ P, ∀ x, R.act p x = x) →
    ∀ g ∈ G, ∀ x, R.act g x = x

variable {𝔾 U : Type*} [Group 𝔾] [AddCommGroup U] (R : RightRep 𝔾 U)

/-- The action as permutations, `g ↦ (x ↦ x g⁻¹)` (a left action). -/
def RightRep.toPerm : 𝔾 →* Equiv.Perm U where
  toFun g := ⟨R.act g⁻¹, R.act g, R.act_act_inv g, R.act_inv_act g⟩
  map_one' := by ext x; simp [R.act_one]
  map_mul' g h := by ext x; simp [R.act_mul]

/-- An additive map that sends a generating set into its closure preserves the closure. -/
theorem map_mem_closure {s : Set U} (f : U →+ U) (h : ∀ x ∈ s, f x ∈ AddSubgroup.closure s) :
    ∀ x ∈ AddSubgroup.closure s, f x ∈ AddSubgroup.closure s := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

/-- A group of operators acting as a `3`-group on a nonzero finite module of characteristic
three has a nonzero fixed vector. -/
theorem exists_fixed_of_threeGroup [Finite U] (h3 : Char3 U) (P : Subgroup 𝔾)
    (hP : ∀ p ∈ P, ∃ n : ℕ, ∀ x, R.act (p ^ (3 ^ n)) x = x) {u : U} (hu : u ≠ 0) :
    ∃ z : U, z ≠ 0 ∧ ∀ p ∈ P, R.act p z = z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set Q := P.map R.toPerm
  have hQ : IsPGroup 3 Q := by
    rintro ⟨_, p, hp, rfl⟩
    obtain ⟨n, hn⟩ := hP p hp
    refine ⟨n, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow]
    ext x
    change R.act (p ^ 3 ^ n)⁻¹ x = x
    conv_lhs => rw [← hn x]
    exact R.act_inv_act _ x
  have hcard : 3 ∣ Nat.card U := by
    have h3u : 3 • u = 0 := by rw [succ_nsmul, two_nsmul]; exact h3 u
    have : addOrderOf u = 3 := addOrderOf_eq_prime h3u hu
    rw [← this]; exact addOrderOf_dvd_natCard u
  have h0 : (0 : U) ∈ MulAction.fixedPoints Q U := by
    rintro ⟨_, p, hp, rfl⟩
    change R.act p⁻¹ 0 = 0
    exact map_zero _
  obtain ⟨z, hz, hz0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hcard h0
  refine ⟨z, Ne.symm hz0, fun p hp => ?_⟩
  have := hz ⟨R.toPerm p⁻¹, p⁻¹, P.inv_mem hp, rfl⟩
  change R.act p⁻¹⁻¹ z = z at this
  rwa [inv_inv] at this

/-- **Lemma 4.1**, assuming Theorem 3.4.  If `U` is combined-simple and admissible and
`u ∈ E(U)` is nonzero, then `G` acts trivially and `U = {0, u, -u}` is the sign line. -/
theorem simplemark (hQ0 : Q0) {𝔾 U : Type} [Group 𝔾] [AddCommGroup U] [Finite U]
    (R : RightRep 𝔾 U) (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hGfin : (G : Set 𝔾).Finite)
    (hG : IsTriality F G) (hGS : G ≤ commS F G) (h3 : Char3 U) (hadm : Admissible R F G)
    (hsimple : ∀ W : AddSubgroup U, (∀ g ∈ G, ∀ w ∈ W, R.act g w ∈ W) →
      (∀ w ∈ W, R.act F.ρ w ∈ W) → (∀ w ∈ W, R.act F.σ w ∈ W) → W = ⊥ ∨ W = ⊤)
    {u : U} (hu : u ≠ 0) (huρ : R.act F.ρ u = u) (huσ : R.act F.σ u = -u) :
    (∀ g ∈ G, ∀ x, R.act g x = x) ∧ (∀ x, x = 0 ∨ x = u ∨ x = -u) ∧
      (∀ x, R.act F.ρ x = x ∧ R.act F.σ x = -x) := by
  -- combined invariance of a subgroup, in the form `hsimple` uses
  have hinvariant : ∀ W : AddSubgroup U, (∀ g ∈ G, ∀ w ∈ W, R.act g w ∈ W) →
      (∀ w ∈ W, R.act F.ρ w ∈ W) → (∀ w ∈ W, R.act F.σ w ∈ W) → (∃ w ∈ W, w ≠ 0) →
      W = ⊤ := by
    intro W h1 h2 h3' ⟨w, hw, hw0⟩
    rcases hsimple W h1 h2 h3' with h | h
    · exact absurd (by rw [h] at hw; exact (AddSubgroup.mem_bot).1 hw) hw0
    · exact h
  -- the `kG`-span of `u` is combined-invariant, so it is all of `U`
  set s := Set.range fun g : G => R.act g u
  have hcyc : AddSubgroup.closure s = ⊤ := by
    apply hinvariant
    · intro g hg
      apply map_mem_closure
      rintro _ ⟨⟨g', hg'⟩, rfl⟩
      apply AddSubgroup.subset_closure
      exact ⟨⟨g' * g, G.mul_mem hg' hg⟩, by simp [R.act_mul]⟩
    · apply map_mem_closure
      rintro _ ⟨⟨g', hg'⟩, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨⟨rc g' F.ρ, hG.conj_ρ g' hg'⟩, ?_⟩
      simp only
      rw [← R.act_mul, show g' * F.ρ = F.ρ * rc g' F.ρ by simp only [rc]; group, R.act_mul, huρ]
    · apply map_mem_closure
      rintro _ ⟨⟨g', hg'⟩, rfl⟩
      have e : R.act F.σ (R.act g' u) = -R.act (rc g' F.σ) u := by
        rw [← R.act_mul, show g' * F.σ = F.σ * rc g' F.σ by simp only [rc]; group, R.act_mul,
          huσ, map_neg]
      simp only
      rw [e]
      exact neg_mem (AddSubgroup.subset_closure ⟨⟨rc g' F.σ, hG.conj_σ g' hg'⟩, rfl⟩)
    · exact ⟨u, AddSubgroup.subset_closure ⟨1, by simp [R.act_one]⟩, hu⟩
  -- the normal `3`-core condition of Theorem 3.4
  have hcore : ∀ P : Subgroup 𝔾, P ≤ G → (∀ g ∈ G, ∀ p ∈ P, rc p g ∈ P) →
      (∀ p ∈ P, rc p F.ρ ∈ P) → (∀ p ∈ P, rc p F.σ ∈ P) →
      (∀ p ∈ P, ∃ n : ℕ, ∀ x, R.act (p ^ (3 ^ n)) x = x) →
      ∀ p ∈ P, ∀ x, R.act p x = x := by
    intro P _ hPn hPρ hPσ hP3
    -- the fixed space of `P`
    let Fix : AddSubgroup U :=
      { carrier := {x | ∀ p ∈ P, R.act p x = x}
        add_mem' := fun ha hb p hp => by rw [map_add, ha p hp, hb p hp]
        zero_mem' := fun p _ => map_zero _
        neg_mem' := fun ha p hp => by rw [map_neg, ha p hp] }
    -- `x ∈ Fix` and `t` normalizing `P` (through `t⁻¹`) give `x t ∈ Fix`
    have hstab : ∀ t : 𝔾, (∀ p ∈ P, rc p t⁻¹ ∈ P) → ∀ x ∈ Fix, R.act t x ∈ Fix := by
      intro t ht x hx p hp
      rw [← R.act_mul, show t * p = rc p t⁻¹ * t by simp only [rc]; group, R.act_mul,
        hx _ (ht p hp)]
    have hFix : Fix = ⊤ := by
      apply hinvariant
      · exact fun g hg => hstab g (fun p hp => hPn _ (G.inv_mem hg) p hp)
      · refine hstab F.ρ (fun p hp => ?_)
        rw [F.ρ_inv, ← rc_rc]; exact hPρ _ (hPρ p hp)
      · refine hstab F.σ (fun p hp => ?_)
        rw [F.σ_inv]; exact hPσ p hp
      · obtain ⟨z, hz0, hz⟩ := exists_fixed_of_threeGroup R h3 P hP3 hu
        exact ⟨z, hz, hz0⟩
    intro p hp x
    have hx : x ∈ Fix := by rw [hFix]; trivial
    exact hx p hp
  have hGtriv := hQ0 𝔾 U R F G hGfin hG hGS h3 hadm u hu huρ huσ hcyc hcore
  -- `U` is the line spanned by `u`
  have hline : ∀ x : U, ∃ k : ℤ, x = k • u := by
    intro x
    have hs : s = {u} := by
      ext y; constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩; exact hGtriv g hg u
      · rintro rfl; exact ⟨1, by simp [R.act_one]⟩
    have hx : x ∈ AddSubgroup.closure s := by rw [hcyc]; trivial
    rw [hs, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, hk.symm⟩
  have h3z : ∀ y : U, (3 : ℤ) • y = 0 := fun y => by
    rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, add_zsmul, add_zsmul, one_zsmul]; exact h3 y
  refine ⟨hGtriv, fun x => ?_, fun x => ?_⟩
  · obtain ⟨k, rfl⟩ := hline x
    have hk : k • u = (k % 3) • u := by
      conv_lhs => rw [← Int.emod_add_ediv_mul k 3]
      rw [add_zsmul, ← smul_smul, h3z, smul_zero, add_zero]
    rw [hk]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
    have h1 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
    interval_cases (k % 3)
    · left; simp
    · right; left; simp
    · right; right
      have := h3z u
      rw [show (3 : ℤ) = 2 + 1 from rfl, add_zsmul, one_zsmul] at this
      exact eq_neg_of_add_eq_zero_left this
  · obtain ⟨k, rfl⟩ := hline x
    rw [map_zsmul, map_zsmul, huρ, huσ, zsmul_neg]
    exact ⟨rfl, rfl⟩

end Doro
