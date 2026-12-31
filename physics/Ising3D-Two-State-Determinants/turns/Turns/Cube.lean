import Turns.CubeRays
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# The group-theoretic dichotomy for common internal actions

The kernel of the action on coordinate axes is the Klein four subgroup.
Any homomorphism from the rotation group either kills this subgroup and
descends to the axis permutations, or is faithful on the entire group.
We also recover the inner automorphism theorem from the four pairs of
inverse three-cycles, without enumerating possible homomorphisms.
-/

namespace Turns.Cube

open Equiv

/-- The identity and the three coordinate half-turns. -/
abbrev V := axes.ker

theorem mem_V (g : G) : g ∈ V ↔ g = 1 ∨ ∃ i, g = flip i := axes_ker g

theorem flip_mem_V (i : Fin 3) : flip i ∈ V := axes_flip i

theorem V_normal : V.Normal := inferInstance

/-- The four even sign changes are parametrized by the image of diagonal 0. -/
def translateEquiv : Fin 4 ≃ V where
  toFun d := ⟨translate d, (show ∀ d, axes (translate d) = 1 by decide +kernel) d⟩
  invFun v := (v : G) 0
  left_inv := translate_zero
  right_inv v := by
    apply Subtype.ext
    change translate ((v : G) 0) = v
    rcases (mem_V _).mp v.property with h | ⟨i, h⟩
    · rw [h]
      rfl
    · rw [h, flip_zero]
      rfl

theorem V_card : Nat.card V = 4 := by
  rw [← Nat.card_congr translateEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem V_isKleinFour : IsKleinFour V where
  card_four := V_card
  exponent_two := by
    have hd : Monoid.exponent V ∣ 2 := by
      apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
      intro v
      apply Subtype.ext
      rw [pow_two]
      change (v : G) * v = 1
      rcases (mem_V _).mp v.property with h | ⟨i, h⟩
      · rw [h, one_mul]
      · rw [h, flip_sq]
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · have hu := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
        (show Monoid.exponent V ∣ 1 by rw [h]) ⟨flip 0, flip_mem_V 0⟩
      rw [pow_one] at hu
      exact (flip_ne_one 0 (congrArg Subtype.val hu)).elim
    · exact h

/-- Only the sign changes commute with all three coordinate half-turns. -/
theorem centralizer_V : Subgroup.centralizer (V : Set G) = V := by
  apply SetLike.ext
  intro g
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    change axes g = 1
    apply Perm.ext
    intro i
    apply flip_inj
    rw [Perm.one_apply, ← conj_flip, ← h _ (flip_mem_V i), mul_inv_cancel_right]
  · intro h x hx
    change axes g = 1 at h
    rcases (mem_V x).mp hx with rfl | ⟨i, rfl⟩
    · rw [mul_one, one_mul]
    · have hc := conj_flip g i
      rw [h, Perm.one_apply, mul_inv_eq_iff_eq_mul] at hc
      exact hc.symm

/-- Passing to the quotient leaves the full permutation group of the axes. -/
noncomputable def quotientAxes : G ⧸ V ≃* Perm (Fin 3) :=
  QuotientGroup.quotientKerEquivOfSurjective axes axes_surjective

theorem flips_conjugate (i j : Fin 3) : ∃ g : G, g * flip i * g⁻¹ = flip j := by
  refine ⟨liftAxes (swap i j), ?_⟩
  rw [conj_flip, axes_lift, swap_apply_left]

section Hom

variable {H : Type*} [Group H] (ρ : G →* H)

/-- Killing any one coordinate half-turn kills all of them. -/
theorem kill_flip_iff (i : Fin 3) : ρ (flip i) = 1 ↔ V ≤ ρ.ker := by
  constructor
  · intro hi x hx
    rw [MonoidHom.mem_ker]
    rcases (mem_V _).mp hx with rfl | ⟨j, rfl⟩
    · exact map_one ρ
    · obtain ⟨g, hg⟩ := flips_conjugate i j
      rw [← hg, map_mul, map_mul, map_inv, hi, mul_one, mul_inv_cancel]
  · exact fun h => h (flip_mem_V i)

/-- The conjugacy calculation rules out an intermediate kernel on V. -/
theorem restriction_dichotomy : Set.InjOn ρ (V : Set G) ∨ V ≤ ρ.ker := by
  by_cases h : V ≤ ρ.ker
  · exact Or.inr h
  left
  intro x hx y hy he
  have hxy : ρ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
  rcases (mem_V _).mp (V.mul_mem hx (V.inv_mem hy)) with h₁ | ⟨i, hi⟩
  · exact mul_inv_eq_one.mp h₁
  · rw [hi] at hxy
    exact (h ((kill_flip_iff ρ i).mp hxy)).elim

/-- If the restriction is faithful, the kernel centralizes V. -/
theorem ker_le_centralizer (h : Set.InjOn ρ (V : Set G)) :
    ρ.ker ≤ Subgroup.centralizer (V : Set G) := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  rw [Subgroup.mem_centralizer_iff]
  intro v hv
  symm
  apply mul_inv_eq_iff_eq_mul.mp
  apply h (V_normal.conj_mem v hv g) hv
  rw [map_mul, map_mul, map_inv, hg, one_mul, inv_one, mul_one]

/-- Faithfulness on the sign changes is equivalent to faithfulness on all rotations. -/
theorem injective_iff : Function.Injective ρ ↔ Set.InjOn ρ (V : Set G) := by
  refine ⟨fun h => h.injOn, fun h => ?_⟩
  have hker := ker_le_centralizer ρ h
  rw [centralizer_V] at hker
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  apply Subgroup.mem_bot.mpr
  exact h (hker hg) V.one_mem ((MonoidHom.mem_ker.mp hg).trans (map_one ρ).symm)

/-- A common action killing V descends uniquely to the permutations of the axes. -/
theorem factor_iff : (∃! f : Perm (Fin 3) →* H, ρ = f.comp axes) ↔ V ≤ ρ.ker := by
  constructor
  · rintro ⟨f, rfl, _⟩ g hg
    change axes g = 1 at hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hg, map_one]
  · intro h
    let f := axes.liftOfRightInverse liftAxes axes_lift ⟨ρ, h⟩
    have hf : f.comp axes = ρ :=
      axes.liftOfRightInverse_comp liftAxes axes_lift ⟨ρ, h⟩
    refine ⟨f, hf.symm, ?_⟩
    intro f' hf'
    apply MonoidHom.ext
    intro a
    obtain ⟨g, rfl⟩ := axes_surjective a
    exact DFunLike.congr_fun (hf'.symm.trans hf.symm) g

theorem hom_dichotomy :
    Function.Injective ρ ∨ ∃! f : Perm (Fin 3) →* H, ρ = f.comp axes := by
  rw [injective_iff, factor_iff]
  exact restriction_dichotomy ρ

end Hom

/-- A generator of the order-three rotations fixing diagonal i. -/
def thirdTurn (i : Fin 4) : G :=
  swap 0 i * (swap 1 2 * swap 2 3) * swap 0 i

theorem thirdTurn_ne : ∀ i : Fin 4, thirdTurn i ≠ 1 := by decide +kernel

theorem thirdTurn_cube : ∀ i : Fin 4, thirdTurn i ^ 3 = 1 := by decide +kernel

theorem thirdTurn_conj : ∀ (g : G) (i : Fin 4),
    g * thirdTurn i * g⁻¹ = thirdTurn (g i) ∨
    g * thirdTurn i * g⁻¹ = (thirdTurn (g i))⁻¹ := by
  decide +kernel

private theorem order_three_fixed : ∀ g : G, g ≠ 1 → g ^ 3 = 1 → ∃! i, g i = i := by
  unfold ExistsUnique
  decide +kernel

/-- Every order-three rotation fixes a unique diagonal. Map each diagonal to
the one fixed by the image of its chosen generator. The two choices of
generator are inverses, hence give the same diagonal. Equivariance makes
this map surjective and identifies the automorphism with conjugation. -/
theorem automorphism_inner (φ : MulAut G) : ∃ p : G, φ = MulAut.conj p := by
  have hfix (i : Fin 4) : ∃! j : Fin 4, φ (thirdTurn i) j = j :=
    order_three_fixed _ ((map_ne_one_iff _ φ.injective).mpr (thirdTurn_ne i))
      (by rw [← map_pow, thirdTurn_cube, map_one])
  let f (i : Fin 4) := (hfix i).exists.choose
  have hf (i : Fin 4) : φ (thirdTurn i) (f i) = f i := (hfix i).exists.choose_spec
  have equivariant (g : G) (i : Fin 4) : f (g i) = φ g (f i) := by
    apply (hfix (g i)).unique (hf (g i))
    have h : φ (g * thirdTurn i * g⁻¹) (φ g (f i)) = φ g (f i) := by
      simp [hf]
    rcases thirdTurn_conj g i with e | e
    · rwa [e] at h
    · rw [e, map_inv] at h
      simpa using (congrArg (φ (thirdTurn (g i))) h).symm
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨g, hg⟩ := φ.surjective (swap (f 0) j)
    exact ⟨g 0, by rw [equivariant, hg, swap_apply_left]⟩
  let p : G := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨p, ?_⟩
  apply MulEquiv.ext
  intro g
  rw [MulAut.conj_apply, eq_comm, mul_inv_eq_iff_eq_mul]
  exact Perm.ext (equivariant g)

/-- An injective endomorphism of the finite rotation group is conjugation
by a rotation. -/
theorem injective_inner (ρ : G →* G) (h : Function.Injective ρ) :
    ∃ p : G, ∀ g, ρ g = p * g * p⁻¹ := by
  let φ := MulEquiv.ofBijective ρ ⟨h, Finite.injective_iff_surjective.mp h⟩
  obtain ⟨p, hp⟩ := automorphism_inner φ
  exact ⟨p, fun g => DFunLike.congr_fun hp g⟩

/-- A faithful proper signed action is the standard action after one rotation
of the internal basis. -/
theorem signed_inner (p : G →* Perm (Fin 3)) (s : G → Fin 3 → ℤˣ)
    (hp : ∀ a, ∏ i, s a i = (p a).sign)
    (hm : ∀ a b i, s (a * b) i = s a (p b i) * s b i)
    (hf : ∀ a b, p a = p b → s a = s b → a = b) :
    ∃ r : G, ∀ g, axes (r * g * r⁻¹) = p g ∧ coeff (r * g * r⁻¹) = s g := by
  obtain ⟨r, hr⟩ := injective_inner _ (rotationHom_injective p s hp hm hf)
  exact ⟨r, fun g => by rw [← hr]; simp⟩

end Turns.Cube
