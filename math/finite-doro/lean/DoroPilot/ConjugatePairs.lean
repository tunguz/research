import DoroPilot.CubeStabilizer

/-!
# Conjugate pairs of translations in Lemma 5.1

The left Moufang law makes every power of a left translation a left translation.
When a permutation commutes with the cube of that translation, its conjugate can be computed
with a translation of 3-power order.
-/

namespace Doro

variable {L : Type*} [MoufangLoop L]

/-- The element obtained by applying the `n`th power of the left translation to the identity. -/
noncomputable def loopPow (x : L) (n : ℕ) : L := (Lperm x ^ n) 1

/-- The permutation version of the left Moufang identity. -/
theorem Lperm_sandwich (x y : L) :
    Lperm x * Lperm y * Lperm x = Lperm ((x * y) * x) :=
  Equiv.Perm.ext fun z => (MoufangLoop.moufang_left x y z).symm

/-- Every natural power of a left translation is the left translation by the corresponding power
of the loop element. -/
theorem Lperm_loopPow (x : L) (n : ℕ) : Lperm (loopPow x n) = Lperm x ^ n := by
  have hex : ∃ y, Lperm x ^ n = Lperm y := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨1, by rw [pow_zero, Lperm_one]⟩
    | one => exact ⟨x, pow_one _⟩
    | more n ih _ =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨(x * y) * x, ?_⟩
      rw [← Lperm_sandwich, pow_succ, pow_succ', hy]
  obtain ⟨y, hy⟩ := hex
  rw [loopPow, hy, Lperm_apply, Loop.mul_one]

/-- Right alternativity from the right Moufang identity with the middle variable equal to one. -/
theorem mul_right_alt (z x : L) : (z * x) * x = z * (x * x) := by
  simpa only [Loop.mul_one, Loop.one_mul] using MoufangLoop.moufang_right x 1 z

/-- A commutant element and its inverse both commute with every element. -/
theorem loopInv_mem_commutant {c : L} (hc : c ∈ commutant L) : loopInv c ∈ commutant L := by
  apply Lperm_eq_Rperm_iff.mp
  rw [← Lperm_inv, ← Rperm_inv, Lperm_eq_Rperm_iff.mpr hc]

/-- The localized semimedial identity in Phillips, Theorem 2.2(1c), with the factors
parenthesized as translations. -/
theorem commutant_semimedial {c : L} (hc : c ∈ commutant L) (x y : L) :
    (c * x) * (x * y) = (x * x) * (c * y) := by
  have hci := loopInv_mem_commutant hc
  calc
    (c * x) * (x * y) = (c * x) * ((loopInv c * (x * y)) * c) := by
      rw [← hc _, mul_loopInv_cancel_left]
    _ = (c * (x * (loopInv c * (x * y)))) * c := MoufangLoop.moufang _ _ _
    _ = (c * ((loopInv c * (x * x)) * y)) * c := by
      rw [← MoufangLoop.moufang_left, ← hci x, mul_right_alt]
    _ = (c * (loopInv c * (x * x))) * (y * c) := (MoufangLoop.moufang _ _ _).symm
    _ = (x * x) * (c * y) := by rw [mul_loopInv_cancel_left, hc y]

/-- The cube of any left translation commutes with a commutant translation.
This is the part of Phillips, Theorem 2.2(2a), used in the cyclic reduction. -/
theorem commute_Lperm_cube {c : L} (hc : c ∈ commutant L) (x : L) :
    Commute (Lperm c) (Lperm x ^ 3) := by
  have hsq (z : L) : Lperm (z * z) = Lperm z ^ 2 := by
    simpa only [Lperm_one, mul_one, Loop.mul_one, pow_two] using (Lperm_sandwich z 1).symm
  have hsemi (z : L) : Lperm (c * z) * Lperm z = Lperm z ^ 2 * Lperm c := by
    rw [← hsq]
    exact Equiv.Perm.ext (commutant_semimedial hc z)
  have hcx : Lperm (c * (x * x)) = Lperm x * Lperm c * Lperm x := by
    rw [Lperm_sandwich, ← hc x, mul_right_alt]
  have h := hsemi (x * x)
  rw [hcx, hsq] at h
  change Lperm c * Lperm x ^ 3 = Lperm x ^ 3 * Lperm c
  calc
    _ = (Lperm x)⁻¹ * (Lperm x * Lperm c * Lperm x * Lperm x ^ 2) := by group
    _ = (Lperm x)⁻¹ * ((Lperm x ^ 2) ^ 2 * Lperm c) := by rw [h]
    _ = _ := by group

/-- When `t` commutes with `u³`, a suitable power `u^r` of 3-power order has the same
conjugation action on `t` as `u`. -/
theorem exists_three_power_conjugator {G : Type*} [Group G] [Finite G] (u t : G)
    (hcomm : Commute t (u ^ 3)) :
    ∃ r k : ℕ, (u ^ r) ^ (3 ^ k) = 1 ∧ (u ^ r)⁻¹ * t * u ^ r = u⁻¹ * t * u := by
  let m := orderOf u
  let q := ordCompl[3] m
  let k := m.factorization 3
  have hm : m ≠ 0 := (orderOf_pos u).ne'
  have hq : ¬ 3 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hm
  have hr : ∃ d j : ℕ, q * d = 3 * j + 1 := by
    have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod with h | h
    · exact ⟨1, q / 3, by omega⟩
    · exact ⟨2, 2 * (q / 3) + 1, by omega⟩
  obtain ⟨d, j, hd⟩ := hr
  refine ⟨q * d, k, ?_, ?_⟩
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨d, by dsimp [m] at *; calc
      q * d * 3 ^ k = (3 ^ k * q) * d := by ac_rfl
      _ = orderOf u * d := by rw [Nat.ordProj_mul_ordCompl_eq_self]⟩
  · have h := (hcomm.pow_right j).eq
    rw [hd, pow_succ, pow_mul, mul_inv_rev]
    calc
      u⁻¹ * ((u ^ 3) ^ j)⁻¹ * t * ((u ^ 3) ^ j * u) =
          u⁻¹ * (((u ^ 3) ^ j)⁻¹ * (t * (u ^ 3) ^ j)) * u := by group
      _ = u⁻¹ * t * u := by rw [h, inv_mul_cancel_left]

/-- The conjugator in the cyclic reduction can be taken to be a left translation. -/
theorem exists_three_primary_Lperm [Finite L] (x : L) (t : Equiv.Perm L)
    (hcomm : Commute t (Lperm x ^ 3)) :
    ∃ (a : L) (k : ℕ), Lperm a ^ (3 ^ k) = 1 ∧
      (Lperm a)⁻¹ * t * Lperm a = (Lperm x)⁻¹ * t * Lperm x := by
  obtain ⟨r, k, hr, h⟩ := exists_three_power_conjugator (Lperm x) t hcomm
  exact ⟨loopPow x r, k, (Lperm_loopPow x r) ▸ hr, (Lperm_loopPow x r) ▸ h⟩

/-- The left translation regarded as an element of the multiplication group. -/
noncomputable abbrev mltLeft (x : L) : mlt L := ⟨Lperm x, Lperm_mem_mlt x⟩

/-- The right translation regarded as an element of the multiplication group. -/
noncomputable abbrev mltRight (x : L) : mlt L := ⟨Rperm x, Rperm_mem_mlt x⟩

/-- The relative multiplication group of a set, generated by its left and right translations
acting on the whole loop. -/
noncomputable def relativeMlt (Q : Set L) : Subgroup (mlt L) :=
  Subgroup.closure (mltLeft '' Q ∪ mltRight '' Q)

theorem mltLeft_mem_relativeMlt {Q : Set L} {a : L} (ha : a ∈ Q) :
    mltLeft a ∈ relativeMlt Q := Subgroup.subset_closure (Or.inl ⟨a, ha, rfl⟩)

theorem mltRight_mem_relativeMlt {Q : Set L} {a : L} (ha : a ∈ Q) :
    mltRight a ∈ relativeMlt Q := Subgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩)

/-- For `g ∈ Mlt(L)`, removing its value at the identity gives an inner mapping. -/
theorem mltLeft_inv_mul_mem_inn (g : mlt L) :
    (mltLeft (g.val 1))⁻¹ * g ∈ inn L := by
  change (Lperm (g.val 1))⁻¹ (g.val 1) = 1
  rw [Lperm_inv, Lperm_apply, loopInv_mul]

/-- The second generator after removing the left translation is `M_{h(c)}⁻¹`. -/
theorem inn_conj_commutant_translation {h : mlt L} (hh : h ∈ inn L) {c : L}
    (hc : c ∈ commutant L) (h3 : c * (c * c) = 1) :
    h * mltLeft c * h⁻¹ = (mltLeft (h.val c) * mltRight (h.val c))⁻¹ := by
  have hpow : Lperm c ^ 3 = 1 := by
    rw [Lperm_pow_three_eq_Lperm_cube hc, h3, Lperm_one]
  have ht : (Mperm c)⁻¹ = Lperm c := by
    apply inv_eq_of_mul_eq_one_left
    rw [Mperm_eq_Lperm_sq_of_mem_commutant hc]
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hpow
  apply Subtype.ext
  change h.val * Lperm c * h.val⁻¹ = (Mperm (h.val c))⁻¹
  calc
    _ = (h.val * Mperm c * h.val⁻¹)⁻¹ := by rw [← ht]; group
    _ = _ := by rw [inn_conj_Mperm hh]

/-- Subgroup of the relative multiplication group after conjugating the pair by `L_x⁻¹`.
Here `a` is any element whose left translation acts like `L_x` by conjugation on `L_c`. -/
theorem conjugatePair_le_relativeMlt {c : L} (hc : c ∈ commutant L)
    (h3 : c * (c * c) = 1) (g : mlt L) {a : L} {Q : Set L} (hcQ : c ∈ Q) (haQ : a ∈ Q)
    (heQ : (((mltLeft (g.val 1))⁻¹ * g : mlt L).val c) ∈ Q)
    (ha : (Lperm a)⁻¹ * Lperm c * Lperm a =
      (Lperm (g.val 1))⁻¹ * Lperm c * Lperm (g.val 1)) :
    Subgroup.closure ({mltLeft c, g * mltLeft c * g⁻¹} : Set (mlt L)) ≤
      (relativeMlt Q).comap (MulAut.conj ((mltLeft (g.val 1))⁻¹)).toMonoidHom := by
  let u := mltLeft (g.val 1)
  let h := u⁻¹ * g
  have hfirst : u⁻¹ * mltLeft c * u = (mltLeft a)⁻¹ * mltLeft c * mltLeft a :=
    Subtype.ext ha.symm
  have hsecond : h * mltLeft c * h⁻¹ =
      (mltLeft (h.val c) * mltRight (h.val c))⁻¹ :=
    inn_conj_commutant_translation (mltLeft_inv_mul_mem_inn g) hc h3
  rw [Subgroup.closure_le]
  rintro _ (rfl | hg)
  · change u⁻¹ * mltLeft c * (u⁻¹)⁻¹ ∈ relativeMlt Q
    rw [inv_inv, hfirst]
    exact mul_mem (mul_mem (inv_mem (mltLeft_mem_relativeMlt haQ))
      (mltLeft_mem_relativeMlt hcQ)) (mltLeft_mem_relativeMlt haQ)
  · rcases Set.mem_singleton_iff.mp hg with rfl
    change u⁻¹ * (g * mltLeft c * g⁻¹) * (u⁻¹)⁻¹ ∈ relativeMlt Q
    have heq : u⁻¹ * (g * mltLeft c * g⁻¹) * (u⁻¹)⁻¹ = h * mltLeft c * h⁻¹ := by
      dsimp [h]; group
    rw [heq, hsecond]
    exact inv_mem (mul_mem (mltLeft_mem_relativeMlt heQ) (mltRight_mem_relativeMlt heQ))

/-- The pair condition in Baer–Suzuki from the local relative multiplication groups of
Lemma 5.1. Only the 3-primary elements `a` of the loop enter its local hypothesis. -/
theorem isPGroup_conjugatePair_of_relative [Finite L] {c : L} (hc : c ∈ commutant L)
    (h3 : c * (c * c) = 1)
    (hlocal : ∀ (h : mlt L), h ∈ inn L → ∀ a : L, (∃ k : ℕ, loopPow a (3 ^ k) = 1) →
      ∃ Q : Set L, c ∈ Q ∧ a ∈ Q ∧ h.val c ∈ Q ∧ IsPGroup 3 (relativeMlt Q))
    (g : mlt L) :
    IsPGroup 3 (Subgroup.closure ({mltLeft c, g * mltLeft c * g⁻¹} : Set (mlt L))) := by
  obtain ⟨a, k, ha, heq⟩ :=
    exists_three_primary_Lperm (g.val 1) (Lperm c) (commute_Lperm_cube hc _)
  have ha1 : loopPow a (3 ^ k) = 1 := by rw [loopPow, ha]; rfl
  obtain ⟨Q, hcQ, haQ, heQ, hQ⟩ :=
    hlocal _ (mltLeft_inv_mul_mem_inn g) a ⟨k, ha1⟩
  have hle := conjugatePair_le_relativeMlt hc h3 g hcQ haQ heQ heq
  exact (hQ.comap_of_injective _ (MulAut.conj _).injective).to_le hle

end Doro
