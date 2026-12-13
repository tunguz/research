import Mathlib

/-!
# Square determinants in unitary centralizers

A unitary transformation whose square is scalar has a nondegenerate invariant
line or plane. Scaling that summand realizes every square of a norm-one element.
The argument uses Hermitian polarization and works also in characteristic two.
-/

namespace Doro

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)
  (hB : ∀ x y, B y x = σ (B x y))
  (T : V →ₗ[K] V) (hT : ∀ x y, B (T x) (T y) = B x y)
  {u : K} (hu : u ≠ 0) (ht : ∀ x, T (T x) = u • x)

include hB hT hu ht in
/-- A norm-one scalar on an invariant subspace, extended by the identity on
the orthogonal complement, is unitary and commutes with T. -/
private theorem scale_invariant_summand (W : V → Prop)
    (hW : ∀ x, W x → W (T x)) (a : K) (ha : σ a * a = 1)
    (C : V →ₗ[K] V)
    (hC : ∀ x, W x → C x = a • x)
    (horth : ∀ x, (∀ y, W y → B y x = 0) → C x = x)
    (hs : ∀ z, ∃ x, W x ∧ ∀ y, W y → B y (z - x) = 0) :
    (∀ z, C (T z) = T (C z)) ∧ (∀ x y, B (C x) (C y) = B x y) := by
  have ec (z x : V) (hx : W x) (hy : ∀ y, W y → B y (z - x) = 0) :
      C z = a • x + (z - x) := by
    calc
      C z = C x + C (z - x) := by rw [← map_add, add_sub_cancel]
      _ = _ := by rw [hC _ hx, horth _ hy]
  constructor
  · intro z
    obtain ⟨x, hx, hx'⟩ := hs z
    have hz : ∀ y, W y → B y (T z - T x) = 0 := by
      intro y hy
      have h := hT (T y) (z - x)
      rw [ht, map_sub T, map_smulₛₗ B, LinearMap.smul_apply, smul_eq_mul, hx' _ (hW y hy)] at h
      exact (mul_eq_zero.mp h).resolve_left (by simpa using hu)
    rw [ec _ _ hx hx', ec _ _ (hW x hx) hz, map_add, map_smul, map_sub]
  · intro z w
    obtain ⟨x, hx, hx'⟩ := hs z
    obtain ⟨y, hy, hy'⟩ := hs w
    have ho : B (z - x) y = 0 := by rw [hB, hx' y hy, map_zero]
    rw [ec _ _ hx hx', ec _ _ hy hy']
    calc
      _ = B (x + (z - x)) (y + (w - y)) := by
        simp only [map_add, LinearMap.add_apply, map_smulₛₗ B, LinearMap.smul_apply,
          map_smul, smul_eq_mul, ho, hy' x hx, mul_zero, add_zero]
        rw [← mul_assoc, mul_comm a, ha, one_mul]
      _ = B z w := by simp

/-- Polarization of the diagonal of a sesquilinear form. No division by two
is needed since the field automorphism is nontrivial. -/
private theorem sesq_diagonal (S : V →ₗ[K] V) (hS : ∀ z, B z (S z) = 0)
    (hσ : ∃ k : K, σ k ≠ k) (hnd : ∀ z, (∀ y, B y z = 0) → z = 0) : ∀ z, S z = 0 := by
  obtain ⟨k, hk⟩ := hσ
  have cross (x y) : B x (S y) + B y (S x) = 0 := by
    have e := hS (x + y)
    rw [map_add B, LinearMap.add_apply, map_add S, map_add, map_add, hS, hS,
      zero_add, add_zero] at e
    exact e
  intro z
  apply hnd
  intro x
  have h := cross x (k • z)
  rw [map_smul S, map_smul, map_smulₛₗ B, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
  have : (σ k - k) * B x (S z) = 0 := by
    linear_combination σ k * cross x z - h
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)

variable [FiniteDimensional K V] (d : K) (hd : σ d * d = 1)

include hB hT hu ht hd in
private theorem unitary_scale_line (x : V) (hx : B x x ≠ 0) (l : K) (he : T x = l • x) :
    ∃ C : V →ₗ[K] V, (∀ z, C (T z) = T (C z)) ∧
      (∀ z w, B (C z) (C w) = B z w) ∧ C.det = d ^ 2 := by
  let f := (B x x)⁻¹ • B x
  have hfx : f x = 1 := by simp [f, hx]
  let C := LinearMap.transvection f ((d ^ 2 - 1) • x)
  let W (z : V) := ∃ a : K, z = a • x
  have hunit : σ (d ^ 2) * d ^ 2 = 1 := by rw [map_pow, ← mul_pow, hd, one_pow]
  suffices h : (∀ z, C (T z) = T (C z)) ∧ (∀ z w, B (C z) (C w) = B z w) by
    refine ⟨C, h.1, h.2, ?_⟩
    unfold C
    rw [LinearMap.transvection.det, map_smul, hfx, smul_eq_mul]
    ring
  apply scale_invariant_summand B hB T hT hu ht W _ (d ^ 2) hunit C
  · rintro _ ⟨c, rfl⟩
    rw [map_smul, show C x = d ^ 2 • x by
      simp only [C, LinearMap.transvection.apply, hfx, one_smul]; module]
    module
  · intro z hz
    have hfz : f z = 0 := by simp [f, hz x ⟨1, (one_smul K x).symm⟩]
    simp [C, LinearMap.transvection.apply, hfz]
  · intro z
    refine ⟨f z • x, ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨c, rfl⟩
    simp only [map_smulₛₗ B, LinearMap.smul_apply, map_sub, map_smul, f, smul_eq_mul]
    field_simp
    ring
  · rintro _ ⟨c, rfl⟩
    exact ⟨c * l, by rw [map_smul, he, mul_smul]⟩

include hB hT hu ht hd in
private theorem unitary_scale_plane (x y : V) (hxy : B x x * B y y - B x y * B y x ≠ 0)
    (a b c e : K) (he : T x = a • x + b • y) (he' : T y = c • x + e • y) :
    ∃ C : V →ₗ[K] V, (∀ z, C (T z) = T (C z)) ∧
      (∀ z w, B (C z) (C w) = B z w) ∧ C.det = d ^ 2 := by
  -- The inverse Gram matrix gives the coordinates of the orthogonal projection.
  let δ := B x x * B y y - B x y * B y x
  let f := δ⁻¹ • (B y y • B x - B x y • B y)
  let g := δ⁻¹ • (B x x • B y - B y x • B x)
  have hfx : f x = 1 := by
    simp only [f, δ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [mul_comm (B y y), inv_mul_cancel₀ hxy]
  have hfy : f y = 0 := by
    simp only [f, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [mul_comm (B y y), sub_self, mul_zero]
  have hgx : g x = 0 := by
    simp only [g, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [mul_comm (B x x), sub_self, mul_zero]
  have hgy : g y = 1 := by
    simp only [g, δ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [mul_comm (B y x), inv_mul_cancel₀ hxy]
  let C := (LinearMap.transvection f ((d - 1) • x)).comp
    (LinearMap.transvection g ((d - 1) • y))
  let W (z : V) := ∃ r s : K, z = r • x + s • y
  suffices h : (∀ z, C (T z) = T (C z)) ∧ (∀ z w, B (C z) (C w) = B z w) by
    refine ⟨C, h.1, h.2, ?_⟩
    unfold C
    rw [LinearMap.det_comp, LinearMap.transvection.det, LinearMap.transvection.det,
      map_smul, map_smul, hgy, hfx, smul_eq_mul]
    ring
  apply scale_invariant_summand B hB T hT hu ht W _ d hd C
  · rintro _ ⟨r, s, rfl⟩
    have ex : C x = d • x := by
      simp [C, LinearMap.transvection.apply, hgx, hfx]
      module
    have ey : C y = d • y := by
      simp [C, LinearMap.transvection.apply, hgy, hfy]
      module
    rw [map_add, map_smul, map_smul, ex, ey]
    module
  · intro z hz
    have hzx := hz x ⟨1, 0, by simp⟩
    have hzy := hz y ⟨0, 1, by simp⟩
    have hfz : f z = 0 := by simp [f, hzx, hzy]
    have hgz : g z = 0 := by simp [g, hzx, hzy]
    simp [C, LinearMap.transvection.apply, hfz, hgz]
  · intro z
    refine ⟨f z • x + g z • y, ⟨_, _, rfl⟩, ?_⟩
    rintro _ ⟨r, s, rfl⟩
    have horth : ∀ t, t = x ∨ t = y → B t (z - (f z • x + g z • y)) = 0 := by
      rintro _ (rfl | rfl) <;>
        simp only [map_sub, map_add, map_smul, f, g, δ, LinearMap.smul_apply,
          LinearMap.sub_apply, smul_eq_mul] <;>
        field_simp <;> ring
    simp only [map_add B, LinearMap.add_apply, map_smulₛₗ B, LinearMap.smul_apply,
      horth x (.inl rfl), horth y (.inr rfl), smul_zero, add_zero]
  · rintro _ ⟨r, s, rfl⟩
    refine ⟨r * a + s * c, r * b + s * e, ?_⟩
    rw [map_add, map_smul, map_smul, he, he']
    module

/-- A unitary transformation with scalar square centralizes a unitary
transformation of prescribed square determinant. -/
theorem unitary_centralizer (B : V →ₛₗ[σ] V →ₗ[K] K) (hB : ∀ x y, B y x = σ (B x y))
    (hσ : ∃ a : K, σ a ≠ a) (hnd : ∀ z, (∀ y, B y z = 0) → z = 0)
    (hx : ∃ x, B x x ≠ 0) (T : V →ₗ[K] V) (hT : ∀ x y, B (T x) (T y) = B x y)
    {u : K} (hu : u ≠ 0) (ht : ∀ x, T (T x) = u • x) (d : K) (hd : σ d * d = 1) :
    ∃ C : V →ₗ[K] V, (∀ z, C (T z) = T (C z)) ∧
      (∀ x y, B (C x) (C y) = B x y) ∧ C.det = d ^ 2 := by
  obtain ⟨x, hx⟩ := hx
  by_cases h : B x x * B (T x) (T x) - B x (T x) * B (T x) x ≠ 0
  · exact unitary_scale_plane B hB T hT hu ht d hd x (T x) h 0 1 u 0
      (by simp) (by simp [ht])
  push Not at h
  rw [hT, sub_eq_zero] at h
  -- Degeneracy of the first Gram matrix supplies a square root of u.
  let l := B x (T x) / B x x
  have hl : l ^ 2 = u := by
    have e := hT x (T x)
    rw [ht, map_smul, smul_eq_mul] at e
    unfold l
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hx), pow_two, pow_two, h]
    calc
      _ = B x (T x) * (u * B (T x) x) := by rw [e]
      _ = _ := by ring
  -- Every nonzero vector in the image of S is a (−l)-eigenvector.
  let S : V →ₗ[K] V := T - l • LinearMap.id
  have s (z : V) : S z = T z - l • z := rfl
  by_cases hS : ∀ z, B z (S z) = 0
  · have ex := sesq_diagonal B S hS hσ hnd x
    rw [s, sub_eq_zero] at ex
    exact unitary_scale_line B hB T hT hu ht d hd x hx l ex
  push Not at hS
  obtain ⟨z, hz⟩ := hS
  have eig : T (S z) = (-l) • S z := by
    rw [s, map_sub, map_smul, ht, ← hl]
    module
  by_cases hy : B (S z) (S z) ≠ 0
  · exact unitary_scale_line B hB T hT hu ht d hd _ hy _ eig
  push Not at hy
  -- An isotropic eigenvector paired nontrivially with z gives a plane.
  have hzy : B z z * B (S z) (S z) - B z (S z) * B (S z) z ≠ 0 := by
    rw [hy, mul_zero, zero_sub, neg_ne_zero, hB z (S z)]
    exact mul_ne_zero hz (by simpa using hz)
  exact unitary_scale_plane B hB T hT hu ht d hd z (S z) hzy l 1 0 (-l)
    (by rw [s, one_smul, add_sub_cancel]) (by rw [eig, zero_smul, zero_add])

end Doro
