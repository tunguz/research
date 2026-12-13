import Mathlib

/-!
# Triality inside an ambient group

This file fixes the conventions of the paper
*The commutant of a finite Moufang loop with trivial nucleus* (draft of 6 December 2026).

* Right conjugation: `x ^ y = y⁻¹ * x * y`, written `rc x y`.
* Right actions.
* We work inside an ambient group `𝔾` (for instance `G ⋊ S`, or `V ⋊ (G ⋊ S)`)
  containing elements `ρ σ` that satisfy the defining relations of `S = S₃`.
  The action of `S` on a subgroup is conjugation in `𝔾`.  This is how the
  paper's split extensions are built, so nothing is lost by working ambiently.

The tactic `s3_simp F` puts words in `ρ, σ` and free letters into a normal form:
products are right-associated, inverses are pushed to letters, `ρ⁻¹ = ρ²`,
`σ⁻¹ = σ`, `σρ = ρ²σ`, `ρ³ = σ² = 1`, and free cancellation is applied.  This is a
complete rewriting system for the free product of a free group with `S₃`, so two
words that are equal *as a formal consequence of the `S₃` relations* get the same
normal form.
-/

namespace Doro

/-- Elements `ρ σ` of a group satisfying `ρ³ = σ² = (ρσ)² = 1`. -/
structure S3Frame (𝔾 : Type*) [Group 𝔾] where
  ρ : 𝔾
  σ : 𝔾
  ρ_cube : ρ * ρ * ρ = 1
  σ_sq : σ * σ = 1
  ρσ_sq : ρ * σ * (ρ * σ) = 1

variable {𝔾 : Type*} [Group 𝔾]

/-- Right conjugation, `rc x y = x ^ y = y⁻¹ * x * y`. -/
def rc (x y : 𝔾) : 𝔾 := y⁻¹ * x * y

/-- The translation `h⁻¹ h^σ` defined by `h` (elements of this form make up `M(G)`). -/
def tr (σ h : 𝔾) : 𝔾 := h⁻¹ * rc h σ

/-- The norm equation `x (σ - 1)(1 + τ + τ²) = 0`, written multiplicatively:
with `y = x⁻¹ x^σ`, it says `y · y^τ · y^{τ²} = 1`. -/
def Norm3 (σ τ x : 𝔾) : Prop :=
  tr σ x * rc (tr σ x) τ * rc (tr σ x) (τ * τ) = 1

/-- The triality identity `m m^ρ m^{ρ²} = 1` for the translation `m = h⁻¹ h^σ`.
It is the norm equation for the frame `(ρ, σ)` itself. -/
def TriId (ρ σ h : 𝔾) : Prop := Norm3 σ ρ h

/-- The moving rotation `τ_m = ρ² m ρ²`. -/
def tau (ρ m : 𝔾) : 𝔾 := ρ * ρ * m * ρ * ρ

namespace S3Frame

variable (F : S3Frame 𝔾)

theorem ρρρ (x : 𝔾) : F.ρ * (F.ρ * (F.ρ * x)) = x := by
  rw [← mul_assoc, ← mul_assoc, F.ρ_cube, one_mul]

theorem ρρρ' : F.ρ * (F.ρ * F.ρ) = 1 := by rw [← mul_assoc, F.ρ_cube]

theorem σσ (x : 𝔾) : F.σ * (F.σ * x) = x := by rw [← mul_assoc, F.σ_sq, one_mul]

theorem σσ' : F.σ * F.σ = 1 := F.σ_sq

theorem ρ_inv : F.ρ⁻¹ = F.ρ * F.ρ := inv_eq_of_mul_eq_one_right F.ρρρ'

theorem σ_inv : F.σ⁻¹ = F.σ := inv_eq_of_mul_eq_one_right F.σ_sq

theorem σρ' : F.σ * F.ρ = F.ρ * (F.ρ * F.σ) := by
  calc F.σ * F.ρ = F.ρ⁻¹ * (F.ρ * F.σ * (F.ρ * F.σ)) * F.σ⁻¹ := by group
    _ = F.ρ * (F.ρ * F.σ) := by rw [F.ρσ_sq, mul_one, F.ρ_inv, F.σ_inv, mul_assoc]

theorem σρ (x : 𝔾) : F.σ * (F.ρ * x) = F.ρ * (F.ρ * (F.σ * x)) := by
  rw [← mul_assoc, F.σρ']; simp only [mul_assoc]

end S3Frame

/-- Normal form for words in the letters of an `S3Frame` and free letters. -/
syntax "s3_simp " term:max (ppSpace Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| s3_simp $F $[$loc]?) =>
    `(tactic| simp only [Doro.rc, Doro.tr, Doro.tau, Doro.Norm3, Doro.TriId, mul_assoc,
        mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
        inv_mul_cancel, mul_one, one_mul, inv_one,
        Doro.S3Frame.ρ_inv $F, Doro.S3Frame.σ_inv $F, Doro.S3Frame.ρρρ $F,
        Doro.S3Frame.ρρρ' $F, Doro.S3Frame.σσ $F, Doro.S3Frame.σσ' $F,
        Doro.S3Frame.σρ $F, Doro.S3Frame.σρ' $F] $[$loc]?)

theorem rc_mul (x y g : 𝔾) : rc (x * y) g = rc x g * rc y g := by
  simp only [rc]; group

theorem rc_rc (x g h : 𝔾) : rc (rc x g) h = rc x (g * h) := by
  simp only [rc]; group

theorem rc_inv (x g : 𝔾) : rc x⁻¹ g = (rc x g)⁻¹ := by
  simp only [rc]; group

theorem rc_pow (x g : 𝔾) (n : ℕ) : rc (x ^ n) g = rc x g ^ n := by
  induction n with
  | zero => simp [rc]
  | succ n ih => rw [pow_succ, rc_mul, ih, pow_succ]

theorem rc_eq_one_iff (x g : 𝔾) : rc x g = 1 ↔ x = 1 := by
  unfold rc
  constructor
  · intro h
    have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    rw [e, h]; group
  · rintro rfl; group

theorem rc_injective (g : 𝔾) : Function.Injective (fun x => rc x g) := by
  intro x y h
  have e : ∀ z : 𝔾, z = g * rc z g * g⁻¹ := fun z => by simp only [rc]; group
  rw [e x, e y]; exact congrArg (fun t => g * t * g⁻¹) h

/-- A subgroup `G` of the ambient group is a *group with triality* for the frame `F` if it
is normalized by `ρ` and `σ` and every translation `m = g⁻¹ g^σ` satisfies `m m^ρ m^{ρ²} = 1`. -/
structure IsTriality (F : S3Frame 𝔾) (G : Subgroup 𝔾) : Prop where
  conj_ρ : ∀ g ∈ G, rc g F.ρ ∈ G
  conj_σ : ∀ g ∈ G, rc g F.σ ∈ G
  tri : ∀ g ∈ G, TriId F.ρ F.σ g

end Doro
