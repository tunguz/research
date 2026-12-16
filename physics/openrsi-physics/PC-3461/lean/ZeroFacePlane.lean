import ZeroFaceGrowth

/- The numerical change of the incoming pair in twoPlane need not be
certified as an inverse. Positivity of the transformed Gram matrix
suffices even with completely arbitrary real coefficients. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ
  s : ℝ
  r : ℝ
  ξ : ℝ

def combine (P Q : Vec) (a b : ℝ) : Vec :=
  ⟨a*P.x+b*Q.x,a*P.y+b*Q.y,a*P.z+b*Q.z,a*P.s+b*Q.s,a*P.r+b*Q.r,a*P.ξ+b*Q.ξ⟩

def pair (M : Form) (P Q : Vec) : ℝ :=
  bilinear M P.x P.y P.z P.s P.r P.ξ Q.x Q.y Q.z Q.s Q.r Q.ξ

variable {M : Form} {P Q : Vec} {a b c d α β : ℝ}

private theorem symm : pair M P Q = pair M Q P := by
  unfold pair bilinear c1 c2 c3 c4 c5
  ring

private theorem right {X : Vec} :
    pair M X (combine P Q a b) = a * pair M X P + b * pair M X Q := by
  simp only [pair,bilinear,combine]
  ring

private theorem transform :
    pair M (combine P Q a b) (combine P Q c d) =
    a*c*pair M P P + (a*d+b*c)*pair M P Q + b*d*pair M Q Q := by
  rw [right, symm (Q := P), symm (Q := Q), right, right, symm (P := Q) (Q := P)]
  ring

/-- The values in a Gram certificate are lower bounds on the two
diagonal entries and an upper bound on the absolute cross term. -/
structure Gram (M : Form) (P Q : Vec) (l h m : ℝ) : Prop where
  left : 0 < l
  right : 0 < h
  strict : m^2 < l*h
  xx : l ≤ pair M P P
  yy : h ≤ pair M Q Q
  xy : |pair M P Q| ≤ m

variable {l h m : ℝ}

theorem Gram.strict_det (g : Gram M P Q l h m) :
    (pair M P Q)^2 < pair M P P * pair M Q Q := by
  have h₁ := mul_self_le_mul_self (abs_nonneg _) g.xy
  rw [← sq, sq_abs, ← sq] at h₁
  exact (h₁.trans_lt g.strict).trans_le (mul_le_mul g.xx g.yy g.right.le (g.left.le.trans g.xx))

theorem Gram.original_det
    (g : Gram M (combine P Q a b) (combine P Q c d) l h m) :
    (pair M P Q)^2 < pair M P P * pair M Q Q := by
  have hd := sub_pos.mpr g.strict_det
  rw [transform, transform, transform] at hd
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sq_nonneg (a*d-b*c))
  convert hd using 1
  ring

theorem Gram.original_left
    (g : Gram M (combine P Q a b) (combine P Q c d) l h m) :
    0 < pair M P P := by
  have hp := g.left.trans_le g.xx
  rw [transform] at hp
  by_cases hb : b = 0
  · rw [hb] at hp
    apply pos_of_mul_pos_right _ (sq_nonneg a)
    convert hp using 1
    ring
  apply pos_of_mul_pos_left _ hp.le
  convert add_pos_of_nonneg_of_pos (sq_nonneg (a*pair M P P + b*pair M P Q))
    (mul_pos (sq_pos_of_ne_zero hb) (sub_pos.mpr g.original_det)) using 1
  ring

theorem Gram.positive
    (g : Gram M (combine P Q a b) (combine P Q c d) l h m)
    (nz : α ≠ 0 ∨ β ≠ 0) :
    0 < pair M (combine P Q α β) (combine P Q α β) := by
  rw [transform]
  by_cases hβ : β = 0
  · have hα := nz.resolve_right (not_not.mpr hβ)
    convert mul_pos (sq_pos_of_ne_zero hα) g.original_left using 1
    rw [hβ]
    ring
  apply pos_of_mul_pos_right _ g.original_left.le
  convert add_pos_of_nonneg_of_pos (sq_nonneg (α*pair M P P + β*pair M P Q))
    (mul_pos (sq_pos_of_ne_zero hβ) (sub_pos.mpr g.original_det)) using 1
  ring

/-- No nonzero direction in the initial two parameters can give a
regular fixed-slope tangent under this certificate. -/
theorem plane_test {B : Band} {x y z s r ξ G A b₀ U V : ℝ → ℝ} {w₀ : ℝ}
    (ret : Return B G A b₀ U V w₀)
    (l₀ : Linear G A b₀ U V x y z s r ξ w₀)
    (g : Gram B.matrix (combine P Q a b) (combine P Q c d) l h m)
    (initial : (⟨x w₀,y w₀,z w₀,s w₀,r w₀,ξ w₀⟩ : Vec) = combine P Q α β)
    (nz : α ≠ 0 ∨ β ≠ 0) : ¬ FixedCap x y z s r ξ := by
  intro hc
  have hp := g.positive nz
  rw [← initial] at hp
  exact (not_lt_of_ge (cap_obstruction ret l₀ hc)) hp

#print axioms Gram.strict_det
#print axioms Gram.original_det
#print axioms Gram.original_left
#print axioms Gram.positive
#print axioms plane_test
end PC3461.Projection.Zero.Face
