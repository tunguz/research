import Turns.ReversalMomentRootCore
import Turns.ReversalMomentRootDef

/-!
# Bounded congruence in the algebra of decaying coefficient series

The modulus μ is uniform over both inert exponents and the marker degree.
The relation compares two series of Gauss norm at most one. We only use
decay for the first component, which will enter into a root coefficient.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic
open PowerSeries Cone.SingleFace
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {μ : ℝ} {f g f' g' : (Inact K)⟦X⟧}

structure Agree (μ : ℝ) (f g : (Inact K)⟦X⟧) : Prop where
  decays : Decays f
  left : Bounded f 1
  right : Bounded g 1
  diff : Bounded (f-g) μ

omit [IsUltrametricDist K] in
theorem Agree.refl (hμ : 0 ≤ μ) (hf : Decays f) (hb : Bounded f 1) :
    Agree μ f f := by
  refine ⟨hf,hb,hb,?_⟩
  rw [sub_self]
  exact bounded_zero.mono hμ

theorem Agree.add (h : Agree μ f g) (h' : Agree μ f' g') :
    Agree μ (f+f') (g+g') := by
  refine ⟨h.decays.add h'.decays,h.left.add' h'.left,h.right.add' h'.right,?_⟩
  rw [show f+f'-(g+g') = (f-g)+(f'-g') by ring]
  exact h.diff.add' h'.diff

omit [IsUltrametricDist K] in
theorem Agree.neg (h : Agree μ f g) : Agree μ (-f) (-g) := by
  refine ⟨h.decays.neg,h.left.neg,h.right.neg,?_⟩
  rw [show -f - -g = -(f-g) by ring]
  exact h.diff.neg

theorem Agree.mul (h : Agree μ f g) (h' : Agree μ f' g') :
    Agree μ (f*f') (g*g') := by
  refine ⟨h.decays.mul h'.decays,?_,?_,?_⟩
  · simpa only [one_mul] using h.left.mul h'.left
  · simpa only [one_mul] using h.right.mul h'.right
  · rw [show f*f'-g*g' = (f-g)*f'+g*(f'-g') by ring]
    have a : Bounded ((f-g)*f') μ := by simpa only [mul_one] using h.diff.mul h'.left
    have b : Bounded (g*(f'-g')) μ := by simpa only [one_mul] using h.right.mul h'.diff
    exact a.add' b

private def relation (K : Type) [NormedField K] [IsUltrametricDist K] (hμ : 0 ≤ μ) :
    Subring ((Inact K)⟦X⟧ × (Inact K)⟦X⟧) where
  carrier := {u | Agree μ u.1 u.2}
  zero_mem' := Agree.refl hμ decays_zero (bounded_zero.mono zero_le_one)
  one_mem' := Agree.refl hμ decays_one bounded_one
  add_mem' := fun h h' => Agree.add h h'
  mul_mem' := fun h h' => Agree.mul h h'
  neg_mem' := fun h => Agree.neg h

theorem decays_line (x : K) : Decays (line x) := (decays_C _).mul decays_X

theorem bounded_line (x : K) : Bounded (line x) ‖x‖ := by
  have h := (bounded_lift x).mul bounded_X
  rw [mul_one] at h
  exact h

theorem Agree.line_zero {x : K} (hx : ‖x‖ ≤ μ) (hμ : μ ≤ 1) :
    Agree μ (line x) 0 := by
  refine ⟨decays_line _,(bounded_line _).mono (hx.trans hμ),bounded_zero.mono zero_le_one,?_⟩
  rw [sub_zero]
  exact (bounded_line _).mono hx

theorem Agree.line_diag {x : K} (hμ : 0 ≤ μ) (hx : ‖x‖ ≤ 1) :
    Agree μ (line x) (line x) := Agree.refl hμ (decays_line _) ((bounded_line _).mono hx)

/-- All four congruences are preserved under the same uniform bound. -/
theorem agree_face {x j q p e g b : K} {d₂ d₃ : Inact K}
    (hx : ‖x‖ ≤ μ) (hj : ‖j‖ ≤ μ) (hq : ‖q‖ ≤ μ) (hμ : μ ≤ 1)
    (hp : ‖p‖ ≤ 1) (he : ‖e‖ ≤ 1) (hg : ‖g‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hd₂ : Bounded (C d₂) 1) (hd₃ : Bounded (C d₃) 1) :
    Agree μ (E (line x) (line j) (line q) (C d₂) (C d₃)) 1 ∧
    Agree μ (-A₀ (line x) (line j) (line q) (line p) (line e) (line g) (C d₂) (C d₃))
      (-(2*line p + 8*line e)+line e*(C d₂+C d₃)) ∧
    Agree μ (-A₁ (line x) (line j) (line q) (line b) (C d₂) (C d₃)) 0 ∧
    Agree μ (-A₂ (line x) (line j) (line q) (C d₂) (C d₃)) 0 := by
  have h₀ := (norm_nonneg x).trans hx
  exact face_congr (relation K h₀)
    (x := line x) (j := line j) (q := line q)
    (p := line p) (e := line e) (g := line g) (b := line b)
    (d₂ := C d₂) (d₃ := C d₃)
    (Agree.line_zero hx hμ) (Agree.line_zero hj hμ) (Agree.line_zero hq hμ)
    (Agree.line_diag h₀ hp) (Agree.line_diag h₀ he) (Agree.line_diag h₀ hg)
    (Agree.line_diag h₀ hb) (Agree.refl h₀ (decays_C _) hd₂) (Agree.refl h₀ (decays_C _) hd₃)

theorem Agree.improve {p e : K} {d₂ d₃ : Inact K}
    (h : Agree μ f (-(2*line p+8*line e)+line e*(C d₂+C d₃)))
    (hd₂ : Bounded (C d₂) 1) (hd₃ : Bounded (C d₃) 1)
    (ε : ℝ) (hε : μ ≤ ε) (hp : ‖p‖ ≤ ε) (he : ‖e‖ ≤ ε) : Bounded f ε := by
  have h2 : Bounded (2 : (Inact K)⟦X⟧) 1 := by
    rw [show (2 : (Inact K)⟦X⟧) = 1 + 1 by ring]
    exact bounded_one.add' bounded_one
  have h4 : Bounded (4 : (Inact K)⟦X⟧) 1 := by
    rw [show (4 : (Inact K)⟦X⟧) = 2 + 2 by ring]
    exact h2.add' h2
  have h8 : Bounded (8 : (Inact K)⟦X⟧) 1 := by
    rw [show (8 : (Inact K)⟦X⟧) = 4 + 4 by ring]
    exact h4.add' h4
  have h2p : Bounded (2*line p) ε := by
    simpa only [one_mul] using h2.mul ((bounded_line p).mono hp)
  have h8e : Bounded (8*line e) ε := by
    simpa only [one_mul] using h8.mul ((bounded_line e).mono he)
  have he' : Bounded (line e * (C d₂ + C d₃)) ε := by
    simpa only [mul_one] using ((bounded_line e).mono he).mul (hd₂.add' hd₃)
  simpa only [sub_add_cancel] using
    (h.diff.mono hε).add' ((h2p.add' h8e).neg.add' he')

end Turns.ReversalMoment.Analytic
