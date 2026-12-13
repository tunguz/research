import DoroPilot.Module

/-!
# Lemma 2.2 (abelian normal sections are admissible), and passage to quotients

> Let `B` be a group with triality and let `A` be an elementary abelian normal `S`-stable
> `3`-subgroup.  Then `A` is admissible for the conjugation action of `B`, and for every
> `S`-quotient of `B` through which this action factors.  The same conclusion holds for
> elementary abelian normal `3`-sections by first taking the corresponding quotient of `B`.

> *Proof.*  The subgroup `{(b₁,b₂) ∈ B² : b₁A = b₂A}` is stable under diagonal triality and
> inherits its identity.  Its first-coordinate copy of `A` and the diagonal copy of `B` give
> an `S`-equivariant split extension. ...

We follow this proof.  The map `(a, g) ↦ (ag, g)` embeds `A ⋊ 𝔾` in `𝔾 × 𝔾`, sending the
frame to the diagonal frame, so the triality identity for `ag` in `A ⋊ 𝔾` follows from the
identities for `ag` and `g` in `𝔾`.  Neither "elementary abelian" nor "`3`-subgroup" is
used: any abelian subgroup `A ≤ B` normalized by the ambient group will do (those hypotheses
only make `A` a module over `𝔽₃`).

The second assertion is `section_admissible_descend`.  If a normal subgroup `K` acts
trivially, the module descends to `𝔾/K` (`RightRep.descend`) and stays admissible over the
image `q(B) ≅ B/(B ∩ K)` (`admissible_descend`).  More generally, admissibility passes along
any homomorphism `q` through which the action factors (`admissible_of_comap_eq`, from the
transfer principle `admissible_comap_iff`).

The last assertion, on normal sections, is `section_admissible_quot`.  As the paper says, we
first pass to the quotient `q : 𝔾 → 𝔾/A₀`.  The section `A₁/A₀` is realized as the image
`q(A₁) ≅ A₁/(A₀ ∩ A₁)`, which is `A₁/A₀` when `A₀ ≤ A₁`.  The first assertion over `q(B)`,
with `admissible_comap_iff`, gives admissibility over `q(B)` (which is `B/A₀` when `A₀ ≤ B`)
and over `B`; `section_admissible_quot_descend` adds the quotients through which the action
factors.  Only `A₁/A₀` abelian is used (`isMulCommutative_map_mk'` turns `[A₁, A₁] ≤ A₀` into
that), and of the inclusions `A₀ ≤ A₁ ≤ B` only `A₁ ≤ B` is assumed.

Statements about `conjRep` and `secRep` need `open scoped IsMulCommutative`, which supplies
the commutative group structure on an abelian subgroup.
-/

open scoped IsMulCommutative

namespace Doro

open SemidirectProduct

variable {𝔾 : Type*} [Group 𝔾]

/-- The conjugation action on an abelian subgroup `A` normalized by the ambient group,
as a right module (written additively). -/
def conjRep (A : Subgroup 𝔾) [IsMulCommutative A] (hA : ∀ g : 𝔾, ∀ a ∈ A, rc a g ∈ A) :
    RightRep 𝔾 (Additive A) where
  act g :=
    { toFun := fun x => Additive.ofMul ⟨rc (Additive.toMul x : A) g, hA g _ (Additive.toMul x).2⟩
      map_zero' := by
        apply Additive.toMul.injective; apply Subtype.ext; simp [rc]
      map_add' := fun x y => by
        apply Additive.toMul.injective; apply Subtype.ext; simp [rc_mul] }
  act_one x := by
    apply Additive.toMul.injective; apply Subtype.ext; simp [rc]
  act_mul g h x := by
    apply Additive.toMul.injective; apply Subtype.ext; simp [rc_rc]

/-- The embedding `A ⋊ 𝔾 → 𝔾 × 𝔾`, `(a, g) ↦ (ag, g)`. -/
def conjEmb (A : Subgroup 𝔾) [IsMulCommutative A] (hA : ∀ g : 𝔾, ∀ a ∈ A, rc a g ∈ A) :
    (conjRep A hA).Ext →* 𝔾 × 𝔾 :=
  SemidirectProduct.lift
    { toFun := fun x => (((Additive.toMul (Multiplicative.toAdd x) : A) : 𝔾), 1)
      map_one' := by simp
      map_mul' := fun x y => by simp }
    ((MonoidHom.id 𝔾).prod (MonoidHom.id 𝔾))
    (fun g => by
      refine MonoidHom.ext fun x => ?_
      simp [RightRep.toAut, conjRep, rc])

section

variable (A : Subgroup 𝔾) [IsMulCommutative A] (hA : ∀ g : 𝔾, ∀ a ∈ A, rc a g ∈ A)

theorem conjEmb_inr (g : 𝔾) : conjEmb A hA (inr g) = (g, g) := by
  simp [conjEmb]

theorem conjEmb_vec_mul_inr (x : Additive A) (g : 𝔾) :
    conjEmb A hA ((conjRep A hA).vec x * inr g) = ((Additive.toMul x : A) * g, g) := by
  simp [conjEmb, RightRep.vec]

theorem conjEmb_injective : Function.Injective (conjEmb A hA) := by
  intro y z h
  rw [← inl_left_mul_inr_right y, ← inl_left_mul_inr_right z] at h ⊢
  have hy := conjEmb_vec_mul_inr A hA (Multiplicative.toAdd y.left) y.right
  have hz := conjEmb_vec_mul_inr A hA (Multiplicative.toAdd z.left) z.right
  simp only [RightRep.vec, ofAdd_toAdd] at hy hz
  rw [hy, hz, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  rw [h2, mul_left_inj] at h1
  have : y.left = z.left := by
    apply Multiplicative.toAdd.injective; apply Additive.toMul.injective
    exact Subtype.ext h1
  rw [this, h2]

end

theorem norm3_prod {ℍ : Type*} [Group ℍ] (σ τ x : 𝔾) (σ' τ' x' : ℍ) :
    Norm3 (σ, σ') (τ, τ') (x, x') ↔ Norm3 σ τ x ∧ Norm3 σ' τ' x' := by
  simp [Norm3, tr, rc, Prod.ext_iff]

/-- **Lemma 2.2, first assertion.**  An abelian subgroup `A ≤ B`, normalized by the ambient
group, is admissible for the conjugation action of a group `B` with triality. -/
theorem section_admissible (F : S3Frame 𝔾) (B : Subgroup 𝔾) (hB : IsTriality F B)
    (A : Subgroup 𝔾) [IsMulCommutative A] (hA : ∀ g : 𝔾, ∀ a ∈ A, rc a g ∈ A) (hAB : A ≤ B) :
    Admissible (conjRep A hA) F B := by
  intro x g hg
  unfold TriId
  rw [← norm3_map_iff _ (conjEmb_injective A hA), conjEmb_inr, conjEmb_inr,
    conjEmb_vec_mul_inr, norm3_prod]
  exact ⟨hB.tri _ (B.mul_mem (hAB (Additive.toMul x).2) hg), hB.tri g hg⟩

/-! ### Passage to quotients through which the action factors -/

section map

variable {𝔾' V : Type*} [Group 𝔾'] [AddCommGroup V]

/-- The pull-back of a right module along a homomorphism. -/
def RightRep.comap (q : 𝔾 →* 𝔾') (R' : RightRep 𝔾' V) : RightRep 𝔾 V where
  act g := R'.act (q g)
  act_one x := by simp [R'.act_one]
  act_mul g h x := by simp [R'.act_mul]

theorem IsTriality.map {F : S3Frame 𝔾} {B : Subgroup 𝔾} (hB : IsTriality F B) (q : 𝔾 →* 𝔾') :
    IsTriality (F.map q) (B.map q) where
  conj_ρ := by
    rintro _ ⟨b, hb, rfl⟩; exact ⟨rc b F.ρ, hB.conj_ρ b hb, map_rc q b F.ρ⟩
  conj_σ := by
    rintro _ ⟨b, hb, rfl⟩; exact ⟨rc b F.σ, hB.conj_σ b hb, map_rc q b F.σ⟩
  tri := by
    rintro _ ⟨b, hb, rfl⟩
    have h := hB.tri b hb
    unfold TriId Norm3 at h ⊢
    simp only [S3Frame.map, ← map_tr, ← map_rc, ← map_mul, h, map_one]

/-- **Transfer along a homomorphism**, behind the second assertion of Lemma 2.2 and the
remark of §2 on faithful images.  If the action of `𝔾` factors through `q : 𝔾 → 𝔾'`, then the
module is admissible over `B` exactly when it is admissible over the image `q(B)`. -/
theorem admissible_comap_iff (q : 𝔾 →* 𝔾') (R' : RightRep 𝔾' V) (F : S3Frame 𝔾)
    (B : Subgroup 𝔾) (hB : IsTriality F B) :
    Admissible (R'.comap q) F B ↔ Admissible R' (F.map q) (B.map q) := by
  rw [admissible_iff_opNorm _ F B hB, admissible_iff_opNorm _ _ _ (hB.map q)]
  have e : ∀ u x, OpNorm (R'.comap q) F.σ (tau F.ρ (tr F.σ u)) x ↔
      OpNorm R' (F.map q).σ (tau (F.map q).ρ (tr (F.map q).σ (q u))) x := by
    intro u x
    simp only [OpNorm, RightRep.comap, S3Frame.map, map_mul, map_tau, map_tr]
  constructor
  · rintro h _ ⟨u, hu, rfl⟩ x; exact (e u x).1 (h u hu x)
  · intro h u hu x; exact (e u x).2 (h (q u) ⟨u, hu, rfl⟩ x)

/-- Admissibility over `B` passes to the image `q(B) ≅ B/(B ∩ ker q)` under any homomorphism
`q` (for example a quotient map) through which the action factors, `R = R' ∘ q`. -/
theorem admissible_of_comap_eq (q : 𝔾 →* 𝔾') (R' : RightRep 𝔾' V) {R : RightRep 𝔾 V}
    (hfac : R'.comap q = R) (F : S3Frame 𝔾) (B : Subgroup 𝔾) (hB : IsTriality F B)
    (hR : Admissible R F B) : Admissible R' (F.map q) (B.map q) :=
  (admissible_comap_iff q R' F B hB).1 (by rw [hfac]; exact hR)

/-- The image of a subgroup normalized by `𝔾`, under a surjective homomorphism
`q : 𝔾 → 𝔾'`, is normalized by `𝔾'`. -/
theorem map_rc_mem (q : 𝔾 →* 𝔾') (hq : Function.Surjective q) (A : Subgroup 𝔾)
    (hA : ∀ g : 𝔾, ∀ a ∈ A, rc a g ∈ A) : ∀ g' : 𝔾', ∀ a' ∈ A.map q, rc a' g' ∈ A.map q := by
  rintro g' _ ⟨a, ha, rfl⟩
  obtain ⟨g, rfl⟩ := hq g'
  exact ⟨rc a g, hA g a ha, map_rc q a g⟩

end map

/-! ### Descent to a quotient through which the action factors -/

section descend

variable {V : Type*} [AddCommGroup V]

/-- A module on which the normal subgroup `K` acts trivially, as a module for `𝔾/K`. -/
def RightRep.descend (R : RightRep 𝔾 V) (K : Subgroup 𝔾) [K.Normal]
    (hK : ∀ k ∈ K, ∀ x, R.act k x = x) : RightRep (𝔾 ⧸ K) V where
  act q := Quotient.liftOn' q R.act (fun a b hab => by
    have h : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    ext x
    have e : b = a * (a⁻¹ * b) := by group
    rw [e, R.act_mul, hK _ h])
  act_one x := R.act_one x
  act_mul q₁ q₂ x := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact R.act_mul a b x

theorem RightRep.comap_descend (R : RightRep 𝔾 V) (K : Subgroup 𝔾) [K.Normal]
    (hK : ∀ k ∈ K, ∀ x, R.act k x = x) : (R.descend K hK).comap (QuotientGroup.mk' K) = R := by
  cases R; rfl

/-- Admissibility over `B` passes to the image `q(B) ≅ B/(B ∩ K)` of `B` in `𝔾/K`, for a normal
subgroup `K` acting trivially. -/
theorem admissible_descend (R : RightRep 𝔾 V) (K : Subgroup 𝔾) [K.Normal]
    (hK : ∀ k ∈ K, ∀ x, R.act k x = x) (F : S3Frame 𝔾) (B : Subgroup 𝔾) (hB : IsTriality F B)
    (hR : Admissible R F B) :
    Admissible (R.descend K hK) (F.map (QuotientGroup.mk' K)) (B.map (QuotientGroup.mk' K)) :=
  admissible_of_comap_eq _ _ (R.comap_descend K hK) F B hB hR

end descend

/-- **Lemma 2.2, second assertion.**  `A` is admissible for every `S`-quotient of `B` through
which the conjugation action factors.  Here `K` is normal in the ambient group and acts
trivially on `A`, and the quotient is the image `q(B) ≅ B/(B ∩ K)` of `B` in `𝔾/K`, which is
`B/K` when `K ≤ B`. -/
theorem section_admissible_descend (F : S3Frame 𝔾) (B : Subgroup 𝔾) (hB : IsTriality F B)
    (A : Subgroup 𝔾) [IsMulCommutative A] (hA : ∀ g : 𝔾, ∀ a ∈ A, rc a g ∈ A) (hAB : A ≤ B)
    (K : Subgroup 𝔾) [K.Normal] (hK : ∀ k ∈ K, ∀ x, (conjRep A hA).act k x = x) :
    Admissible ((conjRep A hA).descend K hK) (F.map (QuotientGroup.mk' K))
      (B.map (QuotientGroup.mk' K)) :=
  admissible_descend _ K hK F B hB (section_admissible F B hB A hA hAB)

/-! ### Normal sections -/

section quot

variable (A₀ A₁ : Subgroup 𝔾) [A₀.Normal]

/-- The image `q(A₁) ≅ A₁/(A₀ ∩ A₁)` of `A₁` under `q = QuotientGroup.mk' A₀ : 𝔾 → 𝔾/A₀` is
abelian once the commutators of `A₁` lie in `A₀`. -/
theorem isMulCommutative_map_mk' (h : ∀ x ∈ A₁, ∀ y ∈ A₁, x⁻¹ * y⁻¹ * x * y ∈ A₀) :
    IsMulCommutative (A₁.map (QuotientGroup.mk' A₀)) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩⟩ := a
  obtain ⟨_, ⟨y, hy, rfl⟩⟩ := b
  apply Subtype.ext
  change QuotientGroup.mk' A₀ x * QuotientGroup.mk' A₀ y =
    QuotientGroup.mk' A₀ y * QuotientGroup.mk' A₀ x
  rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq]
  have e : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y * x := by group
  rw [e]
  exact h y hy x hx

/-- The conjugation action of `𝔾/A₀` on the image `q(A₁)` of `A₁` under
`q = QuotientGroup.mk' A₀`.  It realizes the normal section `A₁/A₀` when `A₀ ≤ A₁`. -/
abbrev secRep (hA₁ : ∀ g : 𝔾, ∀ a ∈ A₁, rc a g ∈ A₁)
    [IsMulCommutative (A₁.map (QuotientGroup.mk' A₀))] :
    RightRep (𝔾 ⧸ A₀) (Additive (A₁.map (QuotientGroup.mk' A₀))) :=
  conjRep (A₁.map (QuotientGroup.mk' A₀)) (map_rc_mem _ (QuotientGroup.mk'_surjective A₀) A₁ hA₁)

/-- **Lemma 2.2, last assertion** (normal sections).  Let `B` have triality, let `A₀` be a
normal subgroup of the ambient group, and let `A₁ ≤ B` be a subgroup normalized by the ambient
group whose image `q(A₁)` in `𝔾/A₀` is abelian (`q = QuotientGroup.mk' A₀`).  Then `q(A₁)` is
admissible for the conjugation action of `q(B)`, and for the conjugation action of `B`
itself, which factors through `q`.  Only `A₁ ≤ B` is assumed, not `A₀ ≤ A₁` or `A₀ ≤ B`:
`q(A₁) ≅ A₁/(A₀ ∩ A₁)` and `q(B) ≅ B/(B ∩ A₀)`, which are the paper's `A₁/A₀` and `B/A₀` when
`A₀ ≤ A₁ ≤ B`.  Further quotients through which the action factors are
`section_admissible_quot_descend`. -/
theorem section_admissible_quot (F : S3Frame 𝔾) (B : Subgroup 𝔾) (hB : IsTriality F B)
    (hA₁ : ∀ g : 𝔾, ∀ a ∈ A₁, rc a g ∈ A₁) (hA₁B : A₁ ≤ B)
    [IsMulCommutative (A₁.map (QuotientGroup.mk' A₀))] :
    Admissible (secRep A₀ A₁ hA₁) (F.map (QuotientGroup.mk' A₀))
        (B.map (QuotientGroup.mk' A₀)) ∧
      Admissible ((secRep A₀ A₁ hA₁).comap (QuotientGroup.mk' A₀)) F B := by
  have h := section_admissible (F.map (QuotientGroup.mk' A₀)) (B.map (QuotientGroup.mk' A₀))
    (hB.map _) (A₁.map (QuotientGroup.mk' A₀))
    (map_rc_mem _ (QuotientGroup.mk'_surjective A₀) A₁ hA₁) (Subgroup.map_mono hA₁B)
  exact ⟨h, (admissible_comap_iff _ _ F B hB).2 h⟩

/-- **Lemma 2.2, last assertion, for the quotients through which the action factors.**  If a
normal subgroup `K` of the ambient group acts trivially on the section, then the section is
admissible over the image of `B` in `𝔾/K`. -/
theorem section_admissible_quot_descend (F : S3Frame 𝔾) (B : Subgroup 𝔾) (hB : IsTriality F B)
    (hA₁ : ∀ g : 𝔾, ∀ a ∈ A₁, rc a g ∈ A₁) (hA₁B : A₁ ≤ B)
    [IsMulCommutative (A₁.map (QuotientGroup.mk' A₀))] (K : Subgroup 𝔾) [K.Normal]
    (hK : ∀ k ∈ K, ∀ x, ((secRep A₀ A₁ hA₁).comap (QuotientGroup.mk' A₀)).act k x = x) :
    Admissible (((secRep A₀ A₁ hA₁).comap (QuotientGroup.mk' A₀)).descend K hK)
      (F.map (QuotientGroup.mk' K)) (B.map (QuotientGroup.mk' K)) :=
  admissible_descend _ K hK F B hB (section_admissible_quot A₀ A₁ F B hB hA₁ hA₁B).2

end quot

end Doro
