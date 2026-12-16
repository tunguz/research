import ZeroFaceScore

/- Interpolate the scaled integer test independently in the four
fields, and then in (2p,p²) by quadratic Bernstein interpolation. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

private theorem mix {x y l h a : ℝ} (lh : l < h) (ha : l ≤ a ∧ a ≤ h)
    (hx : 0 < x) (hy : 0 < y) : 0 < (h-a)*x + (a-l)*y := by
  rcases ha.1.eq_or_lt with hi|hi
  · rw [← hi, sub_self, zero_mul, add_zero]
    exact mul_pos (sub_pos.mpr lh) hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) hx.le)
      (mul_pos (sub_pos.mpr hi) hy)

private theorem line {l h : ℤ} {f : ℤ → Bool} (P : ℝ → ℝ) (ok : ends l h f = true)
    {a : ℝ} (lh : (l:ℝ) < h) (ha : l ≤ a ∧ a ≤ h)
    (lin : (h-l:ℝ)*P a = (h-a)*P l + (a-l)*P h)
    (corner : ∀ i : ℤ, f i = true → 0 < P i) : 0 < P a := by
  have e := Bool.and_eq_true_iff.mp ok
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr lh.le)
  rw [lin]
  exact mix lh ha (corner l e.1) (corner h e.2)

private theorem quadratic {l h : ℤ} {f : ℤ → ℤ → Bool} (P : ℝ → ℝ → ℝ)
    (ok : simplex l h f = true) {a : ℝ} (lh : (l:ℝ) < h) (ha : l ≤ a ∧ a ≤ h)
    (bern : (h-l:ℝ)^2 * P (2*a) (a^2) =
     (h-a)*((h-a)*P (2*l) (l*l) + (a-l)*P (l+h) (l*h)) +
     (a-l)*((h-a)*P (l+h) (l*h) + (a-l)*P (2*h) (h*h)))
    (corner : ∀ i j : ℤ, f i j = true → 0 < P i j) : 0 < P (2*a) (a^2) := by
  simp only [simplex, Bool.and_eq_true] at ok
  have i := corner _ _ ok.1.1
  have j := corner _ _ ok.1.2
  have k := corner _ _ ok.2
  push_cast at i j k
  apply pos_of_mul_pos_right _ (sq_nonneg (h-l:ℝ))
  rw [bern]
  exact mix lh ha (mix lh ha i j) (mix lh ha j k)

set_option maxHeartbeats 5000000 in
theorem tile_pos {M : Form} {g₀ a₁ u₁ l h g₁ : ℤ}
    (ok : tile M g₀ a₁ u₁ l h g₁ = true)
    (sides : (g₀:ℝ) < g₁ ∧ (0:ℝ) < a₁ ∧ (0:ℝ) < u₁ ∧ (l:ℝ) < h)
    {g a u v p : ℝ}
    (hg : g₀ ≤ g ∧ g ≤ g₁) (ha : 0 ≤ a ∧ a ≤ a₁)
    (hu : 0 ≤ u ∧ u ≤ u₁) (hv : 0 ≤ v ∧ v ≤ 3*u₁)
    (hp : l ≤ p ∧ p ≤ h)
    (x y z s r w : ℝ) (nz : Nonzero x y z s r w) :
    0 < score M g a u v (2*p) (p^2) x y z s r w := by
  rcases sides with ⟨sg,sa,su,sp⟩
  unfold tile at ok
  refine line (fun g => score M g a u v (2*p) (p^2) x y z s r w) ok sg hg ?_ ?_
  · unfold score
    ring
  intro i hi
  refine line (fun a => score M i a u v (2*p) (p^2) x y z s r w) hi
    (by push_cast; exact sa) (a := a) (by push_cast; exact ha) ?_ ?_
  · unfold score
    ring
  intro j hj
  refine line (fun u => score M i j u v (2*p) (p^2) x y z s r w) hj
    (by push_cast; exact su) (a := u) (by push_cast; exact hu) ?_ ?_
  · unfold score
    ring
  intro k hk
  refine line (fun v => score M i j k v (2*p) (p^2) x y z s r w) hk
    (by push_cast; positivity) (a := v) (by push_cast; exact hv) ?_ ?_
  · unfold score
    ring
  intro n hn
  refine quadratic (fun p q => score M i j k n p q x y z s r w) hn sp hp ?_ ?_
  · unfold score
    ring
  intro p q hpq
  exact vertex_pos hpq x y z s r w nz

def bilinear (M : Form) (x y z s r w X Y Z S R W : ℝ) :=
  c1 M x y z s r * X + c2 M x y z s r * Y + c3 M x y z s r * Z +
  c4 M x y z s r * S + c5 M x y z s r * R + M.c66*w*W

def energy (M : Form) (x y z s r w : ℝ) := bilinear M x y z s r w x y z s r w

def row₆ (t z w : ℝ) := -t^2*z + w/2

def rate (M : Form) (t G A U V x y z s r w : ℝ) :=
  2 * bilinear M x y z s r w
    (Cone.row₁ t A y z) (Cone.row₂ t U y z s) (Cone.row₃ t G x z)
    (Cone.row₄ t G V x z s r) (Cone.row₅ t U z s r) (row₆ t z w)

set_option maxHeartbeats 2000000 in
theorem tile_growth {M : Form} {g₀ a₁ u₁ l h g₁ : ℤ}
    (ok : tile M g₀ a₁ u₁ l h g₁ = true)
    (sides : (g₀:ℝ) < g₁ ∧ (0:ℝ) < a₁ ∧ (0:ℝ) < u₁ ∧ (l:ℝ) < h)
    {t G A U V : ℝ}
    (hg : g₀ ≤ 100*G ∧ 100*G ≤ g₁) (ha : 0 ≤ 100*A ∧ 100*A ≤ a₁)
    (hu : 0 ≤ 100*U ∧ 100*U ≤ u₁) (hv : 0 ≤ 100*V ∧ 100*V ≤ 3*u₁)
    (ht : l ≤ 450*t ∧ 450*t ≤ h)
    (x y z s r w : ℝ) (nz : Nonzero x y z s r w) :
    14/25 * energy M x y z s r w < rate M t G A U V x y z s r w := by
  have bd := tile_pos ok sides hg ha hu hv ht x y z s r w nz
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 2025000000 by norm_num)
  convert bd using 1
  unfold rate energy bilinear score Cone.row₁ Cone.row₂ Cone.row₃ Cone.row₄ Cone.row₅ row₆
  ring

#print axioms tile_pos
#print axioms tile_growth
end PC3461.Projection.Zero.Face
