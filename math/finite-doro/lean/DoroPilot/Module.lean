import DoroPilot.Criterion

/-!
# Admissible modules

A right `𝔾`-module `V` (here: an additive group with a right action by additive maps) gives
the split extension `V ⋊ 𝔾`.  For a subgroup `G` with triality, the paper calls `V`
*admissible* if the split extension `V ⋊ G`, with `S` acting through `𝔾`, is a group with
triality.  We build `V ⋊ 𝔾` with Mathlib's `SemidirectProduct`, define admissibility
literally as the triality identity for all elements `v g` of `V ⋊ G`, and translate
criterion (1) into the linear equation `(σ - 1)(1 + τ_m + τ_m²) = 0`.
-/

namespace Doro

open SemidirectProduct

/-- A right action of `𝔾` on an additive commutative group `V` by additive maps;
`act g x` is the paper's `x g`. -/
structure RightRep (𝔾 V : Type*) [Group 𝔾] [AddCommGroup V] where
  act : 𝔾 → V →+ V
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act h (act g x)

variable {𝔾 V : Type*} [Group 𝔾] [AddCommGroup V] (R : RightRep 𝔾 V)

namespace RightRep

theorem act_inv_act (g : 𝔾) (x : V) : R.act g⁻¹ (R.act g x) = x := by
  rw [← R.act_mul, mul_inv_cancel, R.act_one]

theorem act_act_inv (g : 𝔾) (x : V) : R.act g (R.act g⁻¹ x) = x := by
  rw [← R.act_mul, inv_mul_cancel, R.act_one]

/-- The left action `g ↦ (x ↦ x g⁻¹)` on `Multiplicative V`, used to form `V ⋊ 𝔾`. -/
def toAut : 𝔾 →* MulAut (Multiplicative V) where
  toFun g :=
    { toFun := fun x => Multiplicative.ofAdd (R.act g⁻¹ (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd (R.act g (Multiplicative.toAdd x))
      left_inv := fun x => by simp [R.act_act_inv]
      right_inv := fun x => by simp [R.act_inv_act]
      map_mul' := fun x y => by simp }
  map_one' := by ext x; simp [R.act_one]
  map_mul' := fun g h => by ext x; simp [R.act_mul]

/-- The split extension `V ⋊ 𝔾`. -/
abbrev Ext := Multiplicative V ⋊[R.toAut] 𝔾

/-- The vector `x` as an element of `V ⋊ 𝔾`. -/
abbrev vec (x : V) : R.Ext := inl (Multiplicative.ofAdd x)

theorem rc_vec (x : V) (g : 𝔾) : rc (R.vec x) (inr g) = R.vec (R.act g x) := by
  have h := inl_aut (φ := R.toAut) g⁻¹ (Multiplicative.ofAdd x)
  rw [inv_inv] at h
  simp only [rc, ← map_inv, RightRep.vec]
  rw [← h]
  simp [toAut]
  rfl

theorem vec_add (x y : V) : R.vec (x + y) = R.vec x * R.vec y := by
  simp [vec, ← map_mul]

theorem vec_neg (x : V) : R.vec (-x) = (R.vec x)⁻¹ := by
  simp [vec, ← map_inv]

theorem vec_eq_one (x : V) : R.vec x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have := inl_injective (φ := R.toAut) (h.trans (map_one _).symm)
    simpa using this
  · rintro rfl; simp [vec]

theorem tr_vec (σ : 𝔾) (x : V) : tr (inr σ) (R.vec x) = R.vec (R.act σ x - x) := by
  rw [tr, rc_vec, ← vec_neg, ← vec_add, neg_add_eq_sub]

end RightRep

/-- The linear norm equation `x (σ - 1)(1 + τ + τ²) = 0`. -/
def OpNorm (σ τ : 𝔾) (x : V) : Prop :=
  (R.act σ x - x) + R.act τ (R.act σ x - x) + R.act (τ * τ) (R.act σ x - x) = 0

theorem norm3_vec_iff (σ τ : 𝔾) (x : V) :
    Norm3 (inr σ) (inr τ) (R.vec x) ↔ OpNorm R σ τ x := by
  unfold Norm3 OpNorm
  rw [RightRep.tr_vec, ← map_mul, RightRep.rc_vec, RightRep.rc_vec, ← RightRep.vec_add,
    ← RightRep.vec_add, RightRep.vec_eq_one]

/-! ### Transport along injective homomorphisms -/

section map

variable {𝔾 ℍ : Type*} [Group 𝔾] [Group ℍ]

theorem map_rc (f : 𝔾 →* ℍ) (x y : 𝔾) : f (rc x y) = rc (f x) (f y) := by
  simp [rc]

theorem map_tr (f : 𝔾 →* ℍ) (σ h : 𝔾) : f (tr σ h) = tr (f σ) (f h) := by
  simp [tr, map_rc]

theorem map_tau (f : 𝔾 →* ℍ) (ρ m : 𝔾) : f (tau ρ m) = tau (f ρ) (f m) := by
  simp [tau]

theorem norm3_map_iff (f : 𝔾 →* ℍ) (hf : Function.Injective f) (σ τ x : 𝔾) :
    Norm3 (f σ) (f τ) (f x) ↔ Norm3 σ τ x := by
  unfold Norm3
  have e : f (tr σ x * rc (tr σ x) τ * rc (tr σ x) (τ * τ)) =
      tr (f σ) (f x) * rc (tr (f σ) (f x)) (f τ) * rc (tr (f σ) (f x)) (f τ * f τ) := by
    simp only [map_mul, map_rc, map_tr]
  rw [← e]
  exact ⟨fun h => hf (h.trans (map_one f).symm), fun h => by rw [h, map_one]⟩

/-- The image of a frame under a homomorphism. -/
def S3Frame.map (f : 𝔾 →* ℍ) (F : S3Frame 𝔾) : S3Frame ℍ where
  ρ := f F.ρ
  σ := f F.σ
  ρ_cube := by simpa using congrArg f F.ρ_cube
  σ_sq := by simpa using congrArg f F.σ_sq
  ρσ_sq := by simpa using congrArg f F.ρσ_sq

end map

/-- **Admissibility, as defined in the paper.**  The split extension `V ⋊ G`, with `S`
acting through `𝔾`, is a group with triality: every element `x g` (`x ∈ V`, `g ∈ G`)
satisfies the triality identity in `V ⋊ 𝔾`. -/
def Admissible (F : S3Frame 𝔾) (G : Subgroup 𝔾) : Prop :=
  ∀ x : V, ∀ g ∈ G, TriId (inr F.ρ : R.Ext) (inr F.σ) (R.vec x * inr g)

/-- **Criterion (1), module form.**  For a group `G` with triality, `V` is admissible iff
`(σ - 1)(1 + τ_m + τ_m²) = 0` on `V` for every `m ∈ M(G)` (including `m = 1`). -/
theorem admissible_iff_opNorm (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) :
    Admissible R F G ↔ ∀ u ∈ G, ∀ x : V, OpNorm R F.σ (tau F.ρ (tr F.σ u)) x := by
  let F' : S3Frame R.Ext := S3Frame.map inr F
  have triG : ∀ g ∈ G, TriId F'.ρ F'.σ (inr g : R.Ext) := fun g hg =>
    (norm3_map_iff inr inr_injective _ _ _).2 (hG.tri g hg)
  have key : ∀ (x : V) (g : 𝔾), g ∈ G →
      (TriId F'.ρ F'.σ (R.vec x * inr g) ↔
        OpNorm R F.σ (tau F.ρ (tr F.σ (rc g (F.ρ * F.ρ))⁻¹)) x) := by
    intro x g hg
    rw [triId_mul_iff F' _ _ (triG g hg), ← norm3_vec_iff]
    simp only [F', S3Frame.map, map_tau, map_tr, map_rc, map_inv, map_mul]
  constructor
  · intro h u hu x
    have hgG : rc u⁻¹ F.ρ ∈ G := hG.conj_ρ _ (G.inv_mem hu)
    have := (key x _ hgG).1 (h x _ hgG)
    rwa [rc_rc_inv] at this
  · intro h x g hg
    exact (key x g hg).2 (h _ (G.inv_mem (hG.conj_ρρ hg)) x)

end Doro
