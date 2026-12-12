import GlobalResult

/- Smooth ambient representative of the lifted horizon map. In
particular this regularity statement includes both axis circles. -/
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Global

def SmoothLift {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    (φ : Spacetime q → Spacetime w) : Prop :=
  ∃ (c d : ℝ) (F : S3 → S3) (L : (ℂ × ℂ) → (ℂ × ℂ)), ContDiff ℝ ∞ L ∧
    (∀ z : S3, L z.val = (F z).val) ∧
    ∀ V R z, φ (V,R,orbit q z) = (c*V+d,R/c,orbit w (F z))

#print axioms SmoothLift
end PC3461.Global
end
