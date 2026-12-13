import DoroPilot.ThreeFrames
import DoroPilot.Clifford
import DoroPilot.Quadratic

/-!
# Lemma 4.4 (three frames), second assertion

> For any such `g`, if a `k[G ⋊ S]`-module `X` satisfies `P_G(X) = 0` and
> `E₁(X) = E_g(X) = E_{g²}(X) = 0`, then `P_M(X) = 0`.

Here `M = ker χ`, `g ∈ M(G)` has `3`-power order and `χ(g) = 1`, `E_m(X)` is the space of
vectors fixed by `τ_m = ρ²mρ²` and negated by `σ`, and `P_H(X)` is the largest
`H`-submodule inside `X⁺`.

We follow the paper's proof.  A simple `M`-submodule `U ⊆ P_M(X)` is chosen; the isotypic
components of its twists `U g^i ρ^j` are indexed by `A = (ZMod 3)²`, and `B ≤ A` is the
stabilizer of the type of `U`.  The three `E`-vanishing hypotheses force `B + ⟨r⟩ = A` for
the images `r = (0,1), (1,1), (2,1)` of `ρ, τ_g, τ_{g²}`, so `B ∋ (1,0)`.  The two remaining
cases `B = ⟨(1,0)⟩` and `B = A` each contradict `P_G(X) = 0`.

This file holds the group-theoretic bookkeeping: `M` is normal in `G` and `S`-stable, and the
elements `e(i,j) = g^i ρ^j` represent `A`, in the sense that `e(a) h ∈ M e(a + h̄)` for
`h = g, ρ`, and `e(a)^σ ∈ M e(-a)`.
-/

namespace Doro

variable {𝔾 : Type*} [Group 𝔾]

/-- `a` normalizes `M` when conjugation by `a` and by `a⁻¹` preserves `M`. -/
theorem mem_nrm_of {M : Subgroup 𝔾} {a : 𝔾} (h1 : ∀ m ∈ M, rc m a ∈ M)
    (h2 : ∀ m ∈ M, rc m a⁻¹ ∈ M) : a ∈ nrm M := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    simpa [rc] using h2 h hh
  · intro hh
    simpa [rc, mul_assoc] using h1 _ hh

section Kernel

variable {G : Subgroup 𝔾} {χ : 𝔾 → ZMod 3} (hχ : ∀ a ∈ G, ∀ b ∈ G, χ (a * b) = χ a + χ b)
include hχ

theorem chi_one : χ 1 = 0 := by
  have := hχ 1 G.one_mem 1 G.one_mem
  rw [one_mul] at this
  linear_combination -this

theorem chi_inv {x : 𝔾} (hx : x ∈ G) : χ x⁻¹ = -χ x := by
  have := hχ x hx x⁻¹ (G.inv_mem hx)
  rw [mul_inv_cancel, chi_one hχ] at this
  linear_combination -this

theorem chi_rc {x h : 𝔾} (hx : x ∈ G) (hh : h ∈ G) : χ (rc x h) = χ x := by
  unfold rc
  rw [hχ _ (G.mul_mem (G.inv_mem hh) hx) _ hh, hχ _ (G.inv_mem hh) _ hx, chi_inv hχ hh]
  ring

theorem chi_pow {x : 𝔾} (hx : x ∈ G) (n : ℕ) : χ (x ^ n) = n * χ x := by
  induction n with
  | zero => simp [chi_one hχ]
  | succ n ih => rw [pow_succ, hχ _ (G.pow_mem hx n) _ hx, ih]; push_cast; ring

variable {M : Subgroup 𝔾} (hM : ∀ h, h ∈ M ↔ h ∈ G ∧ χ h = 0)
include hM

theorem kernel_le : M ≤ G := fun h hh => ((hM h).1 hh).1

theorem kernel_rc {m h : 𝔾} (hm : m ∈ M) (hh : h ∈ G) : rc m h ∈ M := by
  obtain ⟨hmG, hm0⟩ := (hM m).1 hm
  rw [hM]
  exact ⟨G.mul_mem (G.mul_mem (G.inv_mem hh) hmG) hh, by rw [chi_rc hχ hmG hh, hm0]⟩

theorem kernel_mul {a b : 𝔾} (ha : a ∈ G) (hb : b ∈ G) (hab : χ a + χ b = 0) : a * b ∈ M := by
  rw [hM]; exact ⟨G.mul_mem ha hb, by rw [hχ a ha b hb, hab]⟩

theorem G_le_nrm : G ≤ nrm M := fun h hh =>
  mem_nrm_of (fun _ hm => kernel_rc hχ hM hm hh) (fun _ hm => kernel_rc hχ hM hm (G.inv_mem hh))

variable (F : S3Frame 𝔾) (hG : IsTriality F G)
  (hχρ : ∀ h ∈ G, χ (rc h F.ρ) = χ h) (hχσ : ∀ h ∈ G, χ (rc h F.σ) = -χ h)

include hG hχρ in
theorem kernel_rc_ρ {m : 𝔾} (hm : m ∈ M) : rc m F.ρ ∈ M := by
  obtain ⟨hmG, hm0⟩ := (hM m).1 hm
  rw [hM]; exact ⟨hG.conj_ρ m hmG, by rw [hχρ m hmG, hm0]⟩

include hG hχρ in
theorem kernel_rc_ρρ {m : 𝔾} (hm : m ∈ M) : rc m (F.ρ * F.ρ) ∈ M := by
  rw [← rc_rc]; exact kernel_rc_ρ hχ hM F hG hχρ (kernel_rc_ρ hχ hM F hG hχρ hm)

include hG hχσ in
theorem kernel_rc_σ {m : 𝔾} (hm : m ∈ M) : rc m F.σ ∈ M := by
  obtain ⟨hmG, hm0⟩ := (hM m).1 hm
  rw [hM]; exact ⟨hG.conj_σ m hmG, by rw [hχσ m hmG, hm0, neg_zero]⟩

include hG hχρ in
theorem ρ_mem_nrm : F.ρ ∈ nrm M :=
  mem_nrm_of (fun _ hm => kernel_rc_ρ hχ hM F hG hχρ hm)
    (fun _ hm => by rw [F.ρ_inv]; exact kernel_rc_ρρ hχ hM F hG hχρ hm)

include hG hχσ in
theorem σ_mem_nrm : F.σ ∈ nrm M :=
  mem_nrm_of (fun _ hm => kernel_rc_σ hχ hM F hG hχσ hm)
    (fun _ hm => by rw [F.σ_inv]; exact kernel_rc_σ hχ hM F hG hχσ hm)

variable {g : 𝔾} (hgG : g ∈ G) (hgχ : χ g = 1)
include hgG hgχ

theorem g_cube_mem : g ^ 3 ∈ M := by
  rw [hM]; refine ⟨G.pow_mem hgG 3, ?_⟩
  rw [chi_pow hχ hgG, hgχ]; decide

include hG hχρ in
/-- `ρ^j g ∈ M g ρ^j`: the rotation commutes with `g` modulo `M`. -/
theorem ρpow_g (j : ℕ) : ∃ m ∈ M, F.ρ ^ j * g = m * g * F.ρ ^ j := by
  have hρg : F.ρ * g * F.ρ⁻¹ * g⁻¹ ∈ M := by
    have e : F.ρ * g * F.ρ⁻¹ = rc g (F.ρ * F.ρ) := by s3_simp F
    have hG' : rc g (F.ρ * F.ρ) ∈ G := hG.conj_ρρ hgG
    rw [e]
    refine kernel_mul hχ hM hG' (G.inv_mem hgG) ?_
    rw [chi_inv hχ hgG, ← rc_rc, hχρ _ (hG.conj_ρ g hgG), hχρ g hgG]; ring
  induction j with
  | zero => exact ⟨1, M.one_mem, by simp⟩
  | succ j ih =>
    obtain ⟨m, hm, e⟩ := ih
    refine ⟨rc m F.ρ⁻¹ * (F.ρ * g * F.ρ⁻¹ * g⁻¹), M.mul_mem ?_ hρg, ?_⟩
    · rw [F.ρ_inv]; exact kernel_rc_ρρ hχ hM F hG hχρ hm
    · rw [pow_succ', mul_assoc, e]; simp only [rc]; group

/-! ### Representatives of `A = (ZMod 3)²` -/

omit hgχ in
include hG hχρ in
/-- `g^i ρ^j ∈ M e(i,j)`. -/
theorem inCoset_pow (hg3 : g ^ 3 ∈ M) (i j : ℕ) :
    ∃ m ∈ M, g ^ i * F.ρ ^ j = m * (g ^ ((i : ZMod 3).val) * F.ρ ^ ((j : ZMod 3).val)) := by
  rw [ZMod.val_natCast, ZMod.val_natCast]
  refine ⟨(g ^ 3) ^ (i / 3), M.pow_mem hg3 _, ?_⟩
  have hρ3 : F.ρ ^ 3 = 1 := by rw [pow_three']; exact F.ρ_cube
  conv_lhs => rw [← Nat.div_add_mod i 3, ← Nat.div_add_mod j 3]
  rw [pow_add, pow_add, pow_mul, pow_mul, hρ3, one_pow, one_mul, mul_assoc]

end Kernel

/-- The representatives `e(i,j) = g^i ρ^j` of `A = (ZMod 3)²`. -/
def rep (F : S3Frame 𝔾) (g : 𝔾) (a : ZMod 3 × ZMod 3) : 𝔾 := g ^ a.1.val * F.ρ ^ a.2.val

/-- `x ∈ M e(a)`. -/
def InCoset (M : Subgroup 𝔾) (F : S3Frame 𝔾) (g x : 𝔾) (a : ZMod 3 × ZMod 3) : Prop :=
  ∃ m ∈ M, x = m * rep F g a

theorem idx_tau :
    ∀ a : ZMod 3 × ZMod 3, a + (1, 1) = a + (0, 1) + (0, 1) + (1, 0) + (0, 1) + (0, 1) := by
  decide

theorem idx_tau2 :
    ∀ a : ZMod 3 × ZMod 3,
      a + (2, 1) = a + (0, 1) + (0, 1) + (1, 0) + (1, 0) + (0, 1) + (0, 1) := by
  decide

section Index

variable {G : Subgroup 𝔾} {χ : 𝔾 → ZMod 3} (hχ : ∀ a ∈ G, ∀ b ∈ G, χ (a * b) = χ a + χ b)
  {M : Subgroup 𝔾} (hM : ∀ h, h ∈ M ↔ h ∈ G ∧ χ h = 0)
  (F : S3Frame 𝔾) (hG : IsTriality F G) (hχρ : ∀ h ∈ G, χ (rc h F.ρ) = χ h)
  {g : 𝔾} (hgG : g ∈ G) (hgχ : χ g = 1)
include hχ hM hG hχρ hgG hgχ

theorem inCoset_rep (a : ZMod 3 × ZMod 3) : InCoset M F g (rep F g a) a :=
  ⟨1, M.one_mem, (one_mul _).symm⟩

theorem inCoset_mul_ρ {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a) :
    InCoset M F g (x * F.ρ) (a + (0, 1)) := by
  obtain ⟨m, hm, rfl⟩ := h
  obtain ⟨m₂, hm₂, e₂⟩ := inCoset_pow hχ hM F hG hχρ hgG (g_cube_mem hχ hM hgG hgχ) a.1.val
    (a.2.val + 1)
  refine ⟨m * m₂, M.mul_mem hm hm₂, ?_⟩
  have : (((a.1.val : ℕ) : ZMod 3), ((a.2.val + 1 : ℕ) : ZMod 3)) = a + (0, 1) := by
    ext <;> simp
  rw [← this]
  show m * (g ^ a.1.val * F.ρ ^ a.2.val) * F.ρ = m * m₂ *
    (g ^ ((a.1.val : ℕ) : ZMod 3).val * F.ρ ^ ((a.2.val + 1 : ℕ) : ZMod 3).val)
  rw [mul_assoc m m₂, ← e₂, pow_succ]
  simp only [mul_assoc]

theorem inCoset_mul_g {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a) :
    InCoset M F g (x * g) (a + (1, 0)) := by
  obtain ⟨m, hm, rfl⟩ := h
  obtain ⟨m₁, hm₁, e₁⟩ := ρpow_g hχ hM F hG hχρ hgG hgχ a.2.val
  obtain ⟨m₂, hm₂, e₂⟩ := inCoset_pow hχ hM F hG hχρ hgG (g_cube_mem hχ hM hgG hgχ) (a.1.val + 1)
    a.2.val
  have hgi : (g ^ a.1.val)⁻¹ ∈ G := G.inv_mem (G.pow_mem hgG _)
  refine ⟨m * rc m₁ (g ^ a.1.val)⁻¹ * m₂,
    M.mul_mem (M.mul_mem hm (kernel_rc hχ hM hm₁ hgi)) hm₂, ?_⟩
  have : (((a.1.val + 1 : ℕ) : ZMod 3), ((a.2.val : ℕ) : ZMod 3)) = a + (1, 0) := by
    ext <;> simp
  rw [← this]
  calc m * rep F g a * g = m * (g ^ a.1.val * (F.ρ ^ a.2.val * g)) := by
        simp only [rep, mul_assoc]
    _ = m * rc m₁ (g ^ a.1.val)⁻¹ * (g ^ (a.1.val + 1) * F.ρ ^ a.2.val) := by
        rw [e₁]; simp only [rc, pow_succ]; group
    _ = _ := by rw [e₂]; simp only [rep, mul_assoc]

theorem inCoset_mul_g_pow {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a) (k : ℕ) :
    InCoset M F g (x * g ^ k) (a + ((k : ZMod 3), 0)) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero]
    convert h using 1; ext <;> simp
  | succ k ih =>
    have := inCoset_mul_g hχ hM F hG hχρ hgG hgχ ih
    rw [pow_succ, ← mul_assoc]
    convert this using 1
    ext <;> simp [add_assoc]

theorem inCoset_mul_ρ_pow {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a) (k : ℕ) :
    InCoset M F g (x * F.ρ ^ k) (a + (0, (k : ZMod 3))) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero]
    convert h using 1; ext <;> simp
  | succ k ih =>
    have := inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ ih
    rw [pow_succ, ← mul_assoc]
    convert this using 1
    ext <;> simp [add_assoc]

theorem inCoset_mul_rep {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a)
    (b : ZMod 3 × ZMod 3) : InCoset M F g (x * rep F g b) (a + b) := by
  have h1 := inCoset_mul_ρ_pow hχ hM F hG hχρ hgG hgχ
    (inCoset_mul_g_pow hχ hM F hG hχρ hgG hgχ h b.1.val) b.2.val
  rw [rep, ← mul_assoc]
  convert h1 using 1
  ext <;> simp [add_assoc]

theorem inCoset_mul_tau {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a) :
    InCoset M F g (x * tau F.ρ g) (a + (1, 1)) := by
  have := inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ
    (inCoset_mul_g hχ hM F hG hχρ hgG hgχ (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ
      (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ h))))
  rw [tau]
  convert this using 1
  · simp only [mul_assoc]
  · exact idx_tau a

theorem inCoset_mul_tau2 {x : 𝔾} {a : ZMod 3 × ZMod 3} (h : InCoset M F g x a) :
    InCoset M F g (x * tau F.ρ (g * g)) (a + (2, 1)) := by
  have := inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ
    (inCoset_mul_g hχ hM F hG hχρ hgG hgχ (inCoset_mul_g hχ hM F hG hχρ hgG hgχ
      (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ h)))))
  rw [tau]
  convert this using 1
  · simp only [mul_assoc]
  · exact idx_tau2 a

theorem inCoset_rc_σ (hgσ : rc g F.σ = g⁻¹) (a : ZMod 3 × ZMod 3) :
    InCoset M F g (rc (rep F g a) F.σ) (-a) := by
  obtain ⟨m₂, hm₂, e₂⟩ := inCoset_pow hχ hM F hG hχρ hgG (g_cube_mem hχ hM hgG hgχ) (2 * a.1.val)
    (2 * a.2.val)
  refine ⟨((g ^ 3) ^ a.1.val)⁻¹ * m₂,
    M.mul_mem (M.inv_mem (M.pow_mem (g_cube_mem hχ hM hgG hgχ) _)) hm₂, ?_⟩
  have hρσ : rc F.ρ F.σ = F.ρ * F.ρ := by s3_simp F
  have : (((2 * a.1.val : ℕ) : ZMod 3), ((2 * a.2.val : ℕ) : ZMod 3)) = -a := by
    have key : ∀ z : ZMod 3, 2 * z = -z := by decide
    ext <;> simp [key]
  rw [← this]
  show rc (g ^ a.1.val * F.ρ ^ a.2.val) F.σ = ((g ^ 3) ^ a.1.val)⁻¹ * m₂ *
    (g ^ ((2 * a.1.val : ℕ) : ZMod 3).val * F.ρ ^ ((2 * a.2.val : ℕ) : ZMod 3).val)
  rw [mul_assoc _ m₂, ← e₂, rc_mul, rc_pow, rc_pow, hgσ, hρσ, ← pow_two, ← pow_mul]
  group

end Index

theorem RightRep.act_pow_apply {X : Type*} [AddCommGroup X] (R : RightRep 𝔾 X) (r : 𝔾)
    (T : AddMonoid.End X) (hT : ∀ y, T y = R.act r y) (k : ℕ) (x : X) :
    (T ^ k) x = R.act (r ^ k) x := by
  induction k generalizing x with
  | zero => rw [pow_zero, pow_zero, R.act_one]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ', R.act_mul, ← hT]
    exact ih (T x)

theorem σ_tau (F : S3Frame 𝔾) (m : 𝔾) (hm : rc m F.σ = m⁻¹)
    (h : tau F.ρ m * tau F.ρ m * tau F.ρ m = 1) : F.σ * tau F.ρ m = (tau F.ρ m)⁻¹ * F.σ := by
  rw [← eq_inv_of_mul_eq_one_left h, tau_sq F m h]
  have e : m⁻¹ = F.σ * m * F.σ := by rw [← hm]; simp only [rc, F.σ_inv]
  rw [e]; unfold tau; s3_simp F

/-- Pairs of finite facts about `A = (ZMod 3)²` used in the case analysis. -/
theorem idx_line01 : ∀ d : ZMod 3 × ZMod 3, (∀ k : ZMod 3, d ≠ k • ((0, 1) : ZMod 3 × ZMod 3)) →
    (∃ j : ZMod 3, d = (1, j)) ∨ (∃ j : ZMod 3, d + d = (1, j)) := by decide

theorem idx_span11 : ∀ d : ZMod 3 × ZMod 3, (∀ k : ZMod 3, d ≠ k • ((1, 1) : ZMod 3 × ZMod 3)) →
    ∃ i j : Fin 3, (i : ℕ) • ((1, 1) : ZMod 3 × ZMod 3) + (j : ℕ) • d = (1, 0) := by decide

theorem idx_span21 : ∀ d : ZMod 3 × ZMod 3, (∀ k : ZMod 3, d ≠ k • ((2, 1) : ZMod 3 × ZMod 3)) →
    ∃ i j : Fin 3, (i : ℕ) • ((2, 1) : ZMod 3 × ZMod 3) + (j : ℕ) • d = (1, 0) := by decide

theorem idx_cosets : ∀ v : ZMod 3 × ZMod 3, v = (0, 1) ∨ v = (1, 1) ∨ v = (2, 1) →
    ∀ k k' k'' : ZMod 3, (-(1, 0) + k' • v) - ((1, 0) + k • v) ≠ k'' • v := by decide

section Main

variable {X : Type*} [AddCommGroup X] [Finite X]

/-- **Lemma 4.4, second assertion.**  Let `χ : G → ZMod 3` be additive, `ρ`-invariant and
`σ`-negated, with kernel `M`, and let `g = [x₀, σ] ∈ M(G)` have `3`-power order and
`χ(g) = 1`.  If `P_G(X) = 0` and `E₁(X) = E_g(X) = E_{g²}(X) = 0`, then `P_M(X) = 0`. -/
theorem threeframes (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
    (χ : 𝔾 → ZMod 3) (hχ : ∀ a ∈ G, ∀ b ∈ G, χ (a * b) = χ a + χ b)
    (hχρ : ∀ h ∈ G, χ (rc h F.ρ) = χ h) (hχσ : ∀ h ∈ G, χ (rc h F.σ) = -χ h)
    (M : Subgroup 𝔾) (hM : ∀ h, h ∈ M ↔ h ∈ G ∧ χ h = 0)
    {x₀ : 𝔾} (hx₀ : x₀ ∈ G) (hgχ : χ (tr F.σ x₀) = 1) (n : ℕ) (hg3 : tr F.σ x₀ ^ (3 ^ n) = 1)
    (R : RightRep 𝔾 X) (h3 : Char3 X)
    (hPG : ∀ x ∈ posCore R F.σ G, x = 0)
    (hE1 : ∀ x, R.act F.ρ x = x → R.act F.σ x = -x → x = 0)
    (hEg : ∀ x, R.act (tau F.ρ (tr F.σ x₀)) x = x → R.act F.σ x = -x → x = 0)
    (hEg2 : ∀ x, R.act (tau F.ρ (tr F.σ x₀ * tr F.σ x₀)) x = x → R.act F.σ x = -x → x = 0) :
    ∀ x ∈ posCore R F.σ M, x = 0 := by
  set g := tr F.σ x₀ with hg_def
  have hgG : g ∈ G := G.mul_mem (G.inv_mem hx₀) (hG.conj_σ x₀ hx₀)
  have hgσ : rc g F.σ = g⁻¹ := tr_conj_σ F x₀
  have hgN : g ∈ nrm M := G_le_nrm hχ hM hgG
  have hρN : F.ρ ∈ nrm M := ρ_mem_nrm hχ hM F hG hχρ
  have hσN : F.σ ∈ nrm M := σ_mem_nrm hχ hM F hG hχσ
  have hσσ : ∀ y, R.act F.σ (R.act F.σ y) = y := fun y => by
    rw [← R.act_mul, F.σ_sq, R.act_one]
  have hσinv : ∀ y, R.act F.σ y = y → R.act F.σ⁻¹ y = y := fun y hy => by
    conv_lhs => rw [← hy]
    exact R.act_inv_act _ _
  have hρ3 : F.ρ ^ 3 = 1 := by rw [pow_three']; exact F.ρ_cube
  have hσρ : F.σ * F.ρ = F.ρ⁻¹ * F.σ := by s3_simp F
  -- `G = M ⟨g⟩`
  have hdecomp : ∀ h ∈ G, ∃ m ∈ M, h = m * g ^ (χ h).val := by
    intro h hh
    refine ⟨h * (g ^ (χ h).val)⁻¹, kernel_mul hχ hM hh (G.inv_mem (G.pow_mem hgG _)) ?_, by group⟩
    rw [chi_inv hχ (G.pow_mem hgG _), chi_pow hχ hgG, hgχ, ZMod.natCast_zmod_val]; ring
  -- the representatives `e(a)` and twisting by elements of a coset
  have hrepN : ∀ a, rep F g a ∈ nrm M := fun a =>
    (nrm M).mul_mem ((nrm M).pow_mem hgN _) ((nrm M).pow_mem hρN _)
  let eN : ZMod 3 × ZMod 3 → nrm M := fun a => ⟨rep F g a, hrepN a⟩
  have htwC : ∀ (x : 𝔾) (hx : x ∈ nrm M) (a : ZMod 3 × ZMod 3)
      (W : Submodule (opRing R M) X), InCoset M F g x a → twist ⟨x, hx⟩ W = twist (eN a) W := by
    rintro x hx a W ⟨m, hm, rfl⟩
    have : (⟨m * rep F g a, hx⟩ : nrm M) = ⟨m, Subgroup.le_normalizer hm⟩ * eN a := rfl
    rw [this, twist_mul, twist_of_mem ⟨m, Subgroup.le_normalizer hm⟩ hm]
  -- suppose `P_M(X) ≠ 0`
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, hc, hc0⟩ := hcon
  let Cgrp : AddSubgroup X :=
    { carrier := posCore R F.σ M
      add_mem' := fun {a b} ha hb h hh => by
        rw [map_add, map_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => by simp
      neg_mem' := fun {a} ha h hh => by rw [map_neg, map_neg, ha h hh] }
  have hCM : ∀ m ∈ M, ∀ w ∈ Cgrp, R.act m w ∈ Cgrp := fun m hm w hw h hh => by
    have := hw (m * h) (M.mul_mem hm hh)
    rwa [R.act_mul] at this
  let Csub := invSub R M Cgrp hCM
  -- a simple submodule `U ⊆ P_M(X)`
  obtain ⟨U, hUat, hUC⟩ := (eq_bot_or_exists_atom_le Csub).resolve_left (by
    intro h
    have : c ∈ Csub := hc
    rw [h] at this
    exact hc0 ((Submodule.mem_bot _).1 this))
  have : IsSimpleModule (opRing R M) U := isSimpleModule_iff_isAtom.2 hUat
  have hUσ : ∀ u ∈ U, R.act F.σ u = u := fun u hu => by
    simpa [R.act_one] using (hUC hu : u ∈ posCore R F.σ M) 1 M.one_mem
  have hUmσ : ∀ m ∈ M, ∀ u ∈ U, R.act (rc m F.σ) u = R.act m u := fun m hm u hu => by
    simp only [rc, R.act_mul, hσinv u (hUσ u hu)]
    exact (hUC hu : u ∈ posCore R F.σ M) m hm
  have hσU : twist ⟨F.σ, hσN⟩ U = U := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩; change R.act F.σ u ∈ U; rw [hUσ u hu]; exact hu
    · intro u hu; exact ⟨u, hu, hUσ u hu⟩
  -- the isotypic components `Y(a) = Y₀ e(a)`
  set Y0 := isotypicComponent (opRing R M) X U with hY0_def
  let Yf : ZMod 3 × ZMod 3 → Submodule (opRing R M) X := fun a => twist (eN a) Y0
  have hYf_iso : ∀ a, Yf a ∈ isotypicComponents (opRing R M) X := fun a =>
    ⟨twist (eN a) U, isSimpleModule_twist _ _, twist_isotypic _ _⟩
  have hYfne : ∀ a, Yf a ≠ ⊥ := fun a => by
    have := isSimpleModule_twist (eN a) U
    change twist (eN a) Y0 ≠ ⊥
    rw [hY0_def, twist_isotypic]
    exact (bot_lt_isotypicComponent _).ne'
  have hYf0 : Yf 0 = Y0 := by
    have : eN 0 = 1 := Subtype.ext (by simp [eN, rep])
    change twist (eN 0) Y0 = Y0
    rw [this, twist_one]
  have hUY : U ≤ Y0 := Submodule.le_isotypicComponent U
  have hYmul : ∀ (x : 𝔾) (hx : x ∈ nrm M) (a b : ZMod 3 × ZMod 3),
      InCoset M F g (rep F g a * x) b → twist ⟨x, hx⟩ (Yf a) = Yf b := by
    intro x hx a b hab
    change twist ⟨x, hx⟩ (twist (eN a) Y0) = twist (eN b) Y0
    rw [← twist_mul]
    exact htwC _ _ b Y0 hab
  have hrep : ∀ a, InCoset M F g (rep F g a) a := inCoset_rep hχ hM F hG hχρ hgG hgχ
  have hYg : ∀ a, twist ⟨g, hgN⟩ (Yf a) = Yf (a + (1, 0)) := fun a =>
    hYmul _ _ _ _ (inCoset_mul_g hχ hM F hG hχρ hgG hgχ (hrep a))
  have hYρ : ∀ a, twist ⟨F.ρ, hρN⟩ (Yf a) = Yf (a + (0, 1)) := fun a =>
    hYmul _ _ _ _ (inCoset_mul_ρ hχ hM F hG hχρ hgG hgχ (hrep a))
  have hYrep : ∀ a b, twist (eN b) (Yf a) = Yf (a + b) := fun a b =>
    hYmul _ _ _ _ (inCoset_mul_rep hχ hM F hG hχρ hgG hgχ (hrep a) b)
  have hσY0 : twist ⟨F.σ, hσN⟩ Y0 = Y0 := by rw [hY0_def, twist_isotypic, hσU]
  have hYσ : ∀ a, twist ⟨F.σ, hσN⟩ (Yf a) = Yf (-a) := by
    intro a
    have hxN : rc (rep F g a) F.σ ∈ nrm M :=
      (nrm M).mul_mem ((nrm M).mul_mem ((nrm M).inv_mem hσN) (hrepN a)) hσN
    have e1 : (eN a * ⟨F.σ, hσN⟩ : nrm M) = ⟨F.σ, hσN⟩ * ⟨rc (rep F g a) F.σ, hxN⟩ :=
      Subtype.ext (by simp only [Subgroup.coe_mul, eN, rc]; group)
    change twist ⟨F.σ, hσN⟩ (twist (eN a) Y0) = twist (eN (-a)) Y0
    rw [← twist_mul, e1, twist_mul, hσY0]
    exact htwC _ _ _ _ (inCoset_rc_σ hχ hM F hG hχρ hgG hgχ hgσ a)
  -- the stabilizer of the type of `U`
  let P : ZMod 3 × ZMod 3 → Prop := fun d => Yf d = Y0
  have hPadd : ∀ a b, P a → P b → P (a + b) := by
    intro a b ha hb
    change Yf (a + b) = Y0
    rw [← hYrep, ha]
    change twist (eN b) Y0 = Y0
    exact hb
  have hP0 : P 0 := hYf0
  have hPnsmul : ∀ a, P a → ∀ k : ℕ, P (k • a) := by
    intro a ha k
    induction k with
    | zero => rw [zero_smul]; exact hP0
    | succ k ih => rw [succ_nsmul]; exact hPadd _ _ ih ha
  have hPsub : ∀ a b, Yf a = Yf b → P (a - b) := by
    intro a b hab
    change Yf (a - b) = Y0
    rw [sub_eq_add_neg, ← hYrep, hab, hYrep, add_neg_cancel, hYf0]
  -- operators of `3`-power order fix a vector in each nonzero invariant subgroup
  have hfix : ∀ (t : 𝔾) (N : ℕ) (W : AddSubgroup X), (∀ w ∈ W, R.act t w ∈ W) →
      (∀ w ∈ W, R.act (t ^ (3 ^ N)) w = w) → (∃ w ∈ W, w ≠ 0) →
      ∃ z ∈ W, z ≠ 0 ∧ R.act t z = z := by
    rintro t N W hW hT ⟨w, hw, hw0⟩
    exact exists_fixed_of_pow h3 (R.act t) N W hW
      (fun w hw => by rw [RightRep.act_pow_apply R t (R.act t) (fun _ => rfl)]; exact hT w hw)
      hw hw0
  /- `E`-vanishing: for each rotation `r ∈ {ρ, τ_g, τ_{g²}}` with image `v`, the type stabilizer
  `B` is not contained in the line `⟨v⟩`. -/
  have Evan : ∀ (r : 𝔾) (hr : r ∈ nrm M) (v : ZMod 3 × ZMod 3),
      (v = (0, 1) ∨ v = (1, 1) ∨ v = (2, 1)) → r ^ 3 = 1 → F.σ * r = r⁻¹ * F.σ →
      (∀ a, twist ⟨r, hr⟩ (Yf a) = Yf (a + v)) →
      (∀ x, R.act r x = x → R.act F.σ x = -x → x = 0) →
      ∃ d, (∀ k : ZMod 3, d ≠ k • v) ∧ P d := by
    intro r hr v hv hr3 hσr hYr hEr
    by_contra hno
    push_neg at hno
    let w₀ : ZMod 3 × ZMod 3 := (1, 0)
    let A := Set.range fun k : ZMod 3 => Yf (w₀ + k • v)
    let B := Set.range fun k : ZMod 3 => Yf (-w₀ + k • v)
    have hAs : A ⊆ isotypicComponents (opRing R M) X := by
      rintro _ ⟨k, rfl⟩; exact hYf_iso _
    have hBs : B ⊆ isotypicComponents (opRing R M) X := by
      rintro _ ⟨k, rfl⟩; exact hYf_iso _
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨k', hk'⟩
      have hP := hPsub _ _ hk'
      exact hno _ (idx_cosets v hv k k') hP
    have hdisj := sSupIndep.disjoint_sSup_sSup (sSupIndep_isotypicComponents _ _) hAs hBs hAB
      (Set.finite_range _)
    set Z := sSup A
    set Z' := sSup B
    have hZr : twist ⟨r, hr⟩ Z ≤ Z := by
      rw [twist_le_iff]
      refine sSup_le ?_
      rintro _ ⟨k, rfl⟩
      rw [← twist_le_iff, hYr]
      exact le_sSup ⟨k + 1, by simp only [add_smul, one_smul, add_assoc]⟩
    have hZσ : twist ⟨F.σ, hσN⟩ Z ≤ Z' := by
      rw [twist_le_iff]
      refine sSup_le ?_
      rintro _ ⟨k, rfl⟩
      rw [← twist_le_iff, hYσ]
      exact le_sSup ⟨-k, by simp only [neg_add, neg_smul]⟩
    obtain ⟨y, hy, hy0⟩ := Submodule.ne_bot_iff _ |>.1 (hYfne w₀)
    have hmem : Yf w₀ ∈ A := ⟨0, by simp⟩
    have hyZ : y ∈ Z := (le_sSup hmem : Yf w₀ ≤ Z) hy
    obtain ⟨z, hz, hz0, hrz⟩ := hfix r 1 Z.toAddSubgroup
      (fun w hw => hZr (act_mem_twist _ hw))
      (fun w _ => by rw [pow_one, hr3, R.act_one]) ⟨y, hyZ, hy0⟩
    have hrinv : R.act r⁻¹ z = z := by
      conv_lhs => rw [← hrz]
      exact R.act_inv_act _ _
    have hx1 : R.act r (z - R.act F.σ z) = z - R.act F.σ z := by
      rw [map_sub, hrz, ← R.act_mul, hσr, R.act_mul, hrinv]
    have hx2 : R.act F.σ (z - R.act F.σ z) = -(z - R.act F.σ z) := by
      rw [map_sub, hσσ]; abel
    have hx0 := hEr _ hx1 hx2
    have hzσ : R.act F.σ z ∈ Z' := hZσ (act_mem_twist _ hz)
    rw [sub_eq_zero] at hx0
    rw [← hx0] at hzσ
    exact hz0 ((Submodule.disjoint_def.1 hdisj) z hz hzσ)
  -- the three rotations
  have hτN : tau F.ρ g ∈ nrm M := by
    unfold tau
    exact (nrm M).mul_mem ((nrm M).mul_mem ((nrm M).mul_mem ((nrm M).mul_mem hρN hρN) hgN) hρN)
      hρN
  have hτ2N : tau F.ρ (g * g) ∈ nrm M := by
    unfold tau
    exact (nrm M).mul_mem ((nrm M).mul_mem ((nrm M).mul_mem ((nrm M).mul_mem hρN hρN)
      ((nrm M).mul_mem hgN hgN)) hρN) hρN
  have hτ3 : tau F.ρ g ^ 3 = 1 := by rw [pow_three']; exact tau_cube F G hG hx₀
  have hgg : g * g = tr F.σ (rc g F.ρ ^ 2) := by
    rw [← pow_two]; exact (tr_pow F G hG hx₀ 2).symm
  have hτ23 : tau F.ρ (g * g) ^ 3 = 1 := by
    rw [pow_three', hgg]; exact tau_cube F G hG (G.pow_mem (hG.conj_ρ g hgG) 2)
  have hστ : F.σ * tau F.ρ g = (tau F.ρ g)⁻¹ * F.σ :=
    σ_tau F g hgσ (tau_cube F G hG hx₀)
  have hστ2 : F.σ * tau F.ρ (g * g) = (tau F.ρ (g * g))⁻¹ * F.σ := by
    have h := tau_cube F G hG (G.pow_mem (hG.conj_ρ g hgG) 2)
    rw [← hgg] at h
    exact σ_tau F _ (by rw [rc_mul, hgσ, mul_inv_rev]) h
  have hYτ : ∀ a, twist ⟨tau F.ρ g, hτN⟩ (Yf a) = Yf (a + (1, 1)) := fun a =>
    hYmul _ _ _ _ (inCoset_mul_tau hχ hM F hG hχρ hgG hgχ (hrep a))
  have hYτ2 : ∀ a, twist ⟨tau F.ρ (g * g), hτ2N⟩ (Yf a) = Yf (a + (2, 1)) := fun a =>
    hYmul _ _ _ _ (inCoset_mul_tau2 hχ hM F hG hχρ hgG hgχ (hrep a))
  -- `B ∋ (1, 0)`
  have hP10 : P (1, 0) := by
    obtain ⟨d, hd, hPd⟩ := Evan F.ρ hρN (0, 1) (Or.inl rfl) hρ3 hσρ hYρ hE1
    obtain ⟨j, hj⟩ : ∃ j : ZMod 3, P (1, j) := by
      rcases idx_line01 d hd with ⟨j, rfl⟩ | ⟨j, hj⟩
      · exact ⟨j, hPd⟩
      · exact ⟨j, hj ▸ hPadd _ _ hPd hPd⟩
    fin_cases j
    · exact hj
    · obtain ⟨d', hd', hPd'⟩ := Evan _ hτN (1, 1) (Or.inr (Or.inl rfl)) hτ3 hστ hYτ hEg
      obtain ⟨i, k, hik⟩ := idx_span11 d' hd'
      rw [← hik]
      exact hPadd _ _ (hPnsmul _ hj _) (hPnsmul _ hPd' _)
    · obtain ⟨d', hd', hPd'⟩ := Evan _ hτ2N (2, 1) (Or.inr (Or.inr rfl)) hτ23 hστ2 hYτ2 hEg2
      have h21 : P (2, 1) := by
        have := hPadd _ _ hj hj
        convert this using 1; decide
      obtain ⟨i, k, hik⟩ := idx_span21 d' hd'
      rw [← hik]
      exact hPadd _ _ (hPnsmul _ h21 _) (hPnsmul _ hPd' _)
  -- `Y₀` is stable under `g`, `σ` and `M`
  have hY0g : ∀ y ∈ Y0, R.act g y ∈ Y0 := fun y hy => by
    have := act_mem_twist ⟨g, hgN⟩ hy
    rw [← hYf0, hYg, zero_add] at this
    rwa [show Yf (1, 0) = Y0 from hP10] at this
  have hY0gpow : ∀ k : ℕ, ∀ y ∈ Y0, R.act (g ^ k) y ∈ Y0 := by
    intro k
    induction k with
    | zero => intro y hy; simpa [R.act_one] using hy
    | succ k ih => intro y hy; rw [pow_succ, R.act_mul]; exact hY0g _ (ih y hy)
  have hY0σ : ∀ y ∈ Y0, R.act F.σ y ∈ Y0 := fun y hy => by
    have := act_mem_twist ⟨F.σ, hσN⟩ hy
    rwa [hσY0] at this
  have hY0M : ∀ m ∈ M, ∀ y ∈ Y0, R.act m y ∈ Y0 := fun m hm y hy => act_mem_sub R M Y0 hm hy
  have hY0G : ∀ h ∈ G, ∀ y ∈ Y0, R.act h y ∈ Y0 := by
    intro h hh y hy
    obtain ⟨m, hm, e⟩ := hdecomp h hh
    rw [e, R.act_mul]; exact hY0gpow _ _ (hY0M m hm y hy)
  -- a `G`-stable subgroup of `Y₀` inside `X⁺` is zero
  have hposY : ∀ y ∈ Y0, (∀ h ∈ G, R.act h y ∈ Y0 → R.act F.σ (R.act h y) = R.act h y) → y = 0 :=
    fun y hy hpos => hPG y (fun h hh => hpos h hh (hY0G h hh y hy))
  by_cases hP01 : P (0, 1)
  · /- `B = A`: the operators of `g` and `ρ` on `Y₀` centralize those of `M`, and a common
    fixed vector of `g` and `ρ` in `Y₀` lies in `P_G(X)`. -/
    have hY0ρ : ∀ y ∈ Y0, R.act F.ρ y ∈ Y0 := fun y hy => by
      have := act_mem_twist ⟨F.ρ, hρN⟩ hy
      rw [← hYf0, hYρ, zero_add] at this
      rwa [show Yf (0, 1) = Y0 from hP01] at this
    -- `m` and `m^σ` act alike on `Y₀`
    have hYmσ : ∀ m ∈ M, ∀ y ∈ Y0, R.act (rc m F.σ) y = R.act m y := by
      intro m hm y hy
      have hmσ : rc m F.σ ∈ M := kernel_rc_σ hχ hM F hG hχσ hm
      rw [hY0_def, isotypicComponent, sSup_eq_iSup'] at hy
      induction hy using Submodule.iSup_induction' with
      | mem W y hy =>
        obtain ⟨W, ⟨e⟩⟩ := W
        have key : ∀ k (hk : k ∈ M) w (hw : w ∈ W),
            ((e ⟨R.act k w, act_mem_sub R M W hk hw⟩ : U) : X) = R.act k (e ⟨w, hw⟩) := by
          intro k hk w hw
          have := e.map_smul ⟨R.act k, act_mem_opRing R M hk⟩ ⟨w, hw⟩
          exact congrArg Subtype.val this
        have h1 := key _ hmσ y hy
        have h2 := key _ hm y hy
        rw [hUmσ m hm _ (e ⟨y, hy⟩).2, ← h2] at h1
        have := e.injective (Subtype.ext h1)
        exact congrArg Subtype.val this
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    -- `σ k σ` and `k` act alike on `Y₀`
    have hYσk : ∀ k ∈ M, ∀ y ∈ Y0, R.act (F.σ * k * F.σ) y = R.act k y := by
      intro k hk y hy
      have h1 := hYmσ k hk y hy
      simpa only [rc, F.σ_inv] using h1
    -- the operators of `t ∈ {g, ρ}` commute with those of `M` on `Y₀`
    have hcomm : ∀ (t : 𝔾) (htN : t ∈ nrm M) (N : ℕ), F.σ * t * F.σ = t⁻¹ → t ^ (3 ^ N) = 1 →
        (∀ y ∈ Y0, R.act t y ∈ Y0) → (∀ y ∈ Y0, R.act t⁻¹ y ∈ Y0) →
        ∀ m ∈ M, ∀ y ∈ Y0, R.act m (R.act t y) = R.act t (R.act m y) := by
      intro t htN N hσt htN3 hYt hYt' 
      have hconj : ∀ m ∈ M, t⁻¹ * m * t ∈ M := fun m hm => by
        have := (Subgroup.mem_normalizer_iff''.1 htN m).1 hm; exact this
      have hconj' : ∀ m ∈ M, t * m * t⁻¹ ∈ M := fun m hm => act_conj_mem htN hm
      have c1 : ∀ m ∈ M, ∀ y ∈ Y0, R.act (t * m * t⁻¹) y = R.act (t⁻¹ * m * t) y := by
        intro m hm y hy
        have e : F.σ * (t⁻¹ * m * t) * F.σ = t * (F.σ * m * F.σ) * t⁻¹ := by
          have ht' : t⁻¹ = F.σ * t * F.σ := hσt.symm
          rw [ht']
          simp only [mul_assoc, F.σσ, F.σσ', mul_one]
        rw [← hYσk _ (hconj m hm) y hy, e, R.act_mul (t * (F.σ * m * F.σ)), R.act_mul t,
          hYσk m hm _ (hYt y hy), R.act_mul (t * m), R.act_mul t]
      have c2 : ∀ e : ℕ, ∀ m ∈ M, ∀ y ∈ Y0, R.act ((t ^ (2 * e))⁻¹ * m * t ^ (2 * e)) y =
          R.act m y := by
        intro e
        induction e with
        | zero => intro m _ y _; simp
        | succ e ih =>
          intro m hm y hy
          have hm' : (t ^ (2 * e))⁻¹ * m * t ^ (2 * e) ∈ M := by
            have : ∀ k : ℕ, (t ^ k)⁻¹ * m * t ^ k ∈ M := by
              intro k
              induction k with
              | zero => simpa using hm
              | succ k ihk =>
                have := hconj _ ihk
                rw [pow_succ, mul_inv_rev]
                simpa [mul_assoc] using this
            exact this _
          have base := c1 _ (hconj _ hm') y hy
          rw [show t * (t⁻¹ * ((t ^ (2 * e))⁻¹ * m * t ^ (2 * e)) * t) * t⁻¹ =
            (t ^ (2 * e))⁻¹ * m * t ^ (2 * e) by group] at base
          rw [← ih m hm y hy, base]
          congr 1
          rw [show 2 * (e + 1) = 2 * e + 2 by ring, pow_add, pow_two]
          group
      have hodd : 2 * ((3 ^ N + 1) / 2) = 3 ^ N + 1 :=
        Nat.two_mul_div_two_of_even (Odd.add_one (Odd.pow (by decide)))
      have c3 : ∀ m ∈ M, ∀ y ∈ Y0, R.act (t⁻¹ * m * t) y = R.act m y := by
        intro m hm y hy
        have := c2 ((3 ^ N + 1) / 2) m hm y hy
        rwa [hodd, pow_succ, htN3, one_mul] at this
      intro m hm y hy
      have := c3 _ (hconj' m hm) y hy
      rw [show t⁻¹ * (t * m * t⁻¹) * t = m by group] at this
      rw [← R.act_mul, show t * m = t * m * t⁻¹ * t by group, R.act_mul, ← this]
    have hσg : F.σ * g * F.σ = g⁻¹ := by
      rw [← hgσ]; simp only [rc, F.σ_inv]
    have hσρ' : F.σ * F.ρ * F.σ = F.ρ⁻¹ := by s3_simp F
    have hY0g' : ∀ y ∈ Y0, R.act g⁻¹ y ∈ Y0 := fun y hy => by
      rw [show g⁻¹ = g ^ 2 * (g ^ 3)⁻¹ by group, R.act_mul]
      exact hY0M _ (M.inv_mem (g_cube_mem hχ hM hgG hgχ)) _ (hY0gpow 2 y hy)
    have hY0ρ' : ∀ y ∈ Y0, R.act F.ρ⁻¹ y ∈ Y0 := fun y hy => by
      rw [F.ρ_inv, R.act_mul]; exact hY0ρ _ (hY0ρ y hy)
    have hcg := hcomm g hgN n hσg hg3 hY0g hY0g'
    have hcρ := hcomm F.ρ hρN 1 hσρ' (by rw [pow_one, hρ3]) hY0ρ hY0ρ'
    -- `c = [g, ρ] ∈ M` has `3`-power order on `Y₀`
    set c := g⁻¹ * rc g F.ρ with hc_def
    have hcM : c ∈ M :=
      kernel_mul hχ hM (G.inv_mem hgG) (hG.conj_ρ g hgG)
        (by rw [chi_inv hχ hgG, hχρ g hgG]; ring)
    have hgc : ∀ k : ℕ, ∀ y ∈ Y0, R.act ((g * c) ^ k) y = R.act (c ^ k) (R.act (g ^ k) y) := by
      intro k
      induction k with
      | zero => intro y _; simp [R.act_one]
      | succ k ih =>
        intro y hy
        rw [pow_succ (g * c) k, R.act_mul, ih y hy, R.act_mul g c,
          ← hcg _ (M.pow_mem hcM k) _ (hY0gpow k y hy), pow_succ c k, R.act_mul (c ^ k) c,
          pow_succ g k, R.act_mul (g ^ k) g]
    have hcN : ∀ y ∈ Y0, R.act (c ^ (3 ^ n)) y = y := by
      intro y hy
      have h1 := hgc (3 ^ n) y hy
      rw [show g * c = rc g F.ρ by rw [hc_def]; group, ← rc_pow, hg3] at h1
      simpa [rc, R.act_one] using h1.symm
    -- a nonzero vector of `Y₀` fixed by `c`, then by `g`, then by `ρ`
    let Z₁ : AddSubgroup X :=
      { carrier := {y | y ∈ Y0 ∧ R.act c y = y}
        add_mem' := fun ha hb => ⟨Y0.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
        zero_mem' := ⟨Y0.zero_mem, map_zero _⟩
        neg_mem' := fun ha => ⟨Y0.neg_mem ha.1, by rw [map_neg, ha.2]⟩ }
    obtain ⟨y, hy, hy0⟩ := Submodule.ne_bot_iff _ |>.1 (show Y0 ≠ ⊥ from hYf0 ▸ hYfne 0)
    have hZ₁g : ∀ w ∈ Z₁, R.act g w ∈ Z₁ := fun w hw =>
      ⟨hY0g _ hw.1, by rw [hcg c hcM w hw.1, hw.2]⟩
    have hZ₁ρ : ∀ w ∈ Z₁, R.act F.ρ w ∈ Z₁ := fun w hw =>
      ⟨hY0ρ _ hw.1, by rw [hcρ c hcM w hw.1, hw.2]⟩
    obtain ⟨z₁', hz₁', hz₁'0, hcz⟩ := hfix c n Y0.toAddSubgroup (fun w hw => hY0M c hcM w hw)
      hcN ⟨y, hy, hy0⟩
    obtain ⟨z₂, hz₂, hz₂0, hgz₂⟩ := hfix g n Z₁ hZ₁g (fun w hw => by rw [hg3, R.act_one])
      ⟨z₁', ⟨hz₁', hcz⟩, hz₁'0⟩
    let Z₂ : AddSubgroup X :=
      { carrier := {y | y ∈ Z₁ ∧ R.act g y = y}
        add_mem' := fun ha hb => ⟨Z₁.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
        zero_mem' := ⟨Z₁.zero_mem, map_zero _⟩
        neg_mem' := fun ha => ⟨Z₁.neg_mem ha.1, by rw [map_neg, ha.2]⟩ }
    have hZ₂ρ : ∀ w ∈ Z₂, R.act F.ρ w ∈ Z₂ := by
      intro w hw
      refine ⟨hZ₁ρ w hw.1, ?_⟩
      have hcw : R.act c (R.act F.ρ w) = R.act F.ρ w := (hZ₁ρ w hw.1).2
      have hcw' : R.act c⁻¹ (R.act F.ρ w) = R.act F.ρ w := by
        conv_lhs => rw [← hcw]
        exact R.act_inv_act _ _
      rw [← R.act_mul, show F.ρ * g = g * F.ρ * c⁻¹ by rw [hc_def]; simp only [rc]; group,
        R.act_mul, R.act_mul, hw.2, hcw']
    obtain ⟨z₃, hz₃, hz₃0, hρz₃⟩ := hfix F.ρ 1 Z₂ hZ₂ρ
      (fun w hw => by rw [pow_one, hρ3, R.act_one]) ⟨z₂, ⟨hz₂, hgz₂⟩, hz₂0⟩
    -- the common fixed space of `g` and `ρ` in `Y₀`
    let Zf : AddSubgroup X :=
      { carrier := {y | y ∈ Y0 ∧ R.act g y = y ∧ R.act F.ρ y = y}
        add_mem' := fun ha hb =>
          ⟨Y0.add_mem ha.1 hb.1, by rw [map_add, ha.2.1, hb.2.1], by rw [map_add, ha.2.2, hb.2.2]⟩
        zero_mem' := ⟨Y0.zero_mem, map_zero _, map_zero _⟩
        neg_mem' := fun ha => ⟨Y0.neg_mem ha.1, by rw [map_neg, ha.2.1], by rw [map_neg, ha.2.2]⟩ }
    have hginv : ∀ w, R.act g w = w → R.act g⁻¹ w = w := fun w hw => by
      conv_lhs => rw [← hw]
      exact R.act_inv_act _ _
    have hρinv : ∀ w, R.act F.ρ w = w → R.act F.ρ⁻¹ w = w := fun w hw => by
      conv_lhs => rw [← hw]
      exact R.act_inv_act _ _
    have hZfσ : ∀ w ∈ Zf, R.act F.σ w ∈ Zf := by
      intro w hw
      refine ⟨hY0σ w hw.1, ?_, ?_⟩
      · rw [← R.act_mul, show F.σ * g = g⁻¹ * F.σ by
          rw [← hσg]; simp only [mul_assoc, F.σσ, F.σσ', mul_one], R.act_mul, hginv w hw.2.1]
      · rw [← R.act_mul, hσρ, R.act_mul, hρinv w hw.2.2]
    have hZfpos : ∀ w ∈ Zf, R.act F.σ w = w := by
      intro w hw
      have hd : w - R.act F.σ w ∈ Zf := Zf.sub_mem hw (hZfσ w hw)
      have := hE1 _ hd.2.2 (by rw [map_sub, hσσ]; abel)
      exact (sub_eq_zero.mp this).symm
    have hZfM : ∀ m ∈ M, ∀ w ∈ Zf, R.act m w ∈ Zf := fun m hm w hw =>
      ⟨hY0M m hm w hw.1, by rw [← hcg m hm w hw.1, hw.2.1], by rw [← hcρ m hm w hw.1, hw.2.2]⟩
    have hZfG : ∀ h ∈ G, ∀ w ∈ Zf, R.act h w ∈ Zf := by
      intro h hh w hw
      obtain ⟨m, hm, e⟩ := hdecomp h hh
      have hmw := hZfM m hm w hw
      rw [e, R.act_mul]
      have : ∀ k : ℕ, R.act (g ^ k) (R.act m w) = R.act m w := by
        intro k
        induction k with
        | zero => simp [R.act_one]
        | succ k ih => rw [pow_succ, R.act_mul, ih, hmw.2.1]
      rw [this]; exact hmw
    have hz₃Zf : z₃ ∈ Zf := ⟨hz₃.1.1, hz₃.2, hρz₃⟩
    exact hz₃0 (hPG z₃ (fun h hh => hZfpos _ (hZfG h hh z₃ hz₃Zf)))
  · /- `B = ⟨(1,0)⟩`: `Y₀, Y₀ρ, Y₀ρ²` are distinct isotypic components, so `Y₀` has no negative
    vectors; then `Y₀ ⊆ P_G(X) = 0`. -/
    have hP02 : ¬ P (0, 2) := fun h => hP01 (by
      have := hPadd _ _ h h
      convert this using 1; decide)
    have hYf1 : Yf (0, 1) = twist ⟨F.ρ, hρN⟩ Y0 := by rw [← hYf0, hYρ, zero_add]
    have hYf2 : Yf (0, 2) = twist ⟨F.ρ, hρN⟩ (Yf (0, 1)) := by
      rw [hYρ]; rfl
    have hneg : ∀ y ∈ Y0, R.act F.σ y = -y → y = 0 := by
      intro y hy hσy
      have hρy : R.act F.ρ y ∈ Yf (0, 1) := by rw [hYf1]; exact act_mem_twist _ hy
      have hρρy : R.act F.ρ (R.act F.ρ y) ∈ Yf (0, 2) := by rw [hYf2]; exact act_mem_twist _ hρy
      set s := y + R.act F.ρ y + R.act F.ρ (R.act F.ρ y)
      have hs1 : R.act F.ρ s = s := by
        simp only [s, map_add, R.act_ρρρ F]; abel
      have hs2 : R.act F.σ s = -s := by
        have a1 : R.act F.σ (R.act F.ρ y) = -R.act F.ρ (R.act F.ρ y) := by
          rw [← R.act_mul, show F.ρ * F.σ = F.σ * (F.ρ * F.ρ) by s3_simp F, R.act_mul, hσy,
            map_neg, R.act_mul]
        have a2 : R.act F.σ (R.act F.ρ (R.act F.ρ y)) = -R.act F.ρ y := by
          rw [← R.act_mul, ← R.act_mul, show F.ρ * (F.ρ * F.σ) = F.σ * F.ρ by s3_simp F,
            R.act_mul, hσy, map_neg]
        simp only [s, map_add, hσy, a1, a2]; abel
      have hs0 := hE1 s hs1 hs2
      have hyin : y ∈ sSup ({Yf (0, 1), Yf (0, 2)} : Set (Submodule (opRing R M) X)) := by
        rw [sSup_pair]
        have : y = -(R.act F.ρ y + R.act F.ρ (R.act F.ρ y)) := by
          rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hs0
        rw [this]
        exact Submodule.neg_mem _ (Submodule.add_mem_sup hρy hρρy)
      have hd := (sSupIndep_isotypicComponents (opRing R M) X).disjoint_sSup
        (show Y0 ∈ isotypicComponents (opRing R M) X from hYf0 ▸ hYf_iso 0)
        (show ({Yf (0, 1), Yf (0, 2)} : Set _) ⊆ isotypicComponents (opRing R M) X by
          rintro _ (rfl | rfl) <;> exact hYf_iso _)
        (by
          rintro (h | h)
          · exact hP01 h.symm
          · exact hP02 h.symm)
      exact (Submodule.disjoint_def.1 hd) y hy hyin
    have hY0pos : ∀ y ∈ Y0, R.act F.σ y = y := by
      intro y hy
      have := hneg (y - R.act F.σ y) (Y0.sub_mem hy (hY0σ y hy)) (by rw [map_sub, hσσ]; abel)
      exact (sub_eq_zero.mp this).symm
    obtain ⟨u, hu, hu0⟩ := Submodule.ne_bot_iff _ |>.1 hUat.1
    exact hu0 (hposY u (hUY hu) (fun h _ hhy => hY0pos _ hhy))

end Main

end Doro
