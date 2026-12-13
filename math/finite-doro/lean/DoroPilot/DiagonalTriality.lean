import DoroPilot.SimpleTrialityClassification

/-! # Triality rotation on conjugacy classes of involutions

Comparing the triality norms at y and xy shows that a translation conjugate
to its rotation has cube one. In particular every involutory translation
has an orbit of length three on conjugacy classes.
-/

namespace Doro.AutomorphismTriality

variable {B : Type*} [Group B] {r s : MulAut B}

/-- The triality norm prevents the rotation from preserving the conjugacy
class of any translation of order other than one or three. -/
theorem cube_of_isConj (T : AutomorphismTriality r s) (x : B)
    (hc : IsConj (r (x⁻¹ * s x)) (x⁻¹ * s x)) : (x⁻¹ * s x)^3 = 1 := by
  let m := x⁻¹ * s x
  obtain ⟨y, hy⟩ := isConj_iff.mp hc
  change y * r m * y⁻¹ = m at hy
  let k := y⁻¹ * s y
  have hm : r m = y⁻¹ * m * y := by
    calc
      _ = y⁻¹ * (y * r m * y⁻¹) * y := by group
      _ = _ := by rw [hy]
  have sm : s m = m⁻¹ := by simp [m, T.square]
  have sr (u : B) : s (r u) = r (r (s u)) := by
    apply r.injective
    rw [T.cube]
    exact T.square (r (s (r u))) ▸ congrArg s (T.dihedral u)
  have m2 : r (r m) = (s y)⁻¹ * m * s y := by
    have h := congrArg s hm
    rw [sr, sm, map_inv, map_inv, map_mul s, map_mul s, map_inv s, sm] at h
    exact inv_injective (by simpa only [mul_inv_rev, inv_inv, mul_assoc] using h)
  have slide : k * r (r m) = r m * k := by
    unfold k
    rw [m2, hm]
    group
  have slide' : r k * m = r (r m) * r k := by
    simpa only [map_mul, T.cube] using congrArg r slide
  have hxy : (x*y)⁻¹ * s (x*y) = r m * k := by
    rw [hm]
    unfold k m
    rw [map_mul]
    group
  have eq := T.norm (x*y)
  dsimp only at eq
  rw [hxy, map_mul r (r m) k, map_mul r (r (r m)) (r k), T.cube] at eq
  have nk : k * r k * r (r k) = 1 := T.norm y
  apply r.injective
  rw [map_pow, map_one]
  change (r m)^3 = 1
  calc
    _ = (r m)^3 * (k * r k * r (r k)) := by rw [nk, mul_one]
    _ = r m * (r m * (r m * k)) * r k * r (r k) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = r m * (r m * (k * r (r m))) * r k * r (r k) := by rw [slide]
    _ = r m * (k * r (r m)) * (r (r m) * r k) * r (r k) := by
      conv_lhs => rw [← mul_assoc (r m) k (r (r m)), ← slide]
      simp only [mul_assoc]
    _ = 1 := by rw [← slide']; simpa only [mul_assoc] using eq

end Doro.AutomorphismTriality
