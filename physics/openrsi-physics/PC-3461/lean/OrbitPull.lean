import OrbitFrame

/- A continuous representative of a quotient map is tested by its
C³ regularity and by metric preservation at the point in question.
The change of chart and its inverse scale the metric by reciprocal
constants, so these tests are equivalent at fixed cosmological constant. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Orbit
open Global AdSGeometry

abbrev MetricField := E → E → E → ℝ

def field (a : Space) : MetricField := fun x y z => a.chart.g x y z

def Pull (A B : MetricField) (c : ℝ) (x : E) (f : E → E) : Prop :=
  ContDiffAt ℝ 3 f x ∧ ∀ y z, B (f x) (D f x y) (D f x z) = c*A x y z

theorem Pull.trans {A B C : MetricField} {c d : ℝ} {x : E} {f g : E → E}
    (h : Pull A B c x f) (k : Pull B C d (f x) g) : Pull A C (d*c) x (g ∘ f) := by
  refine ⟨k.1.comp x h.1,fun y z => ?_⟩
  have e := ((k.1.differentiableAt (by simp)).hasFDerivAt.comp x
    (h.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  change C (g (f x)) _ _ = _
  rw [D,e,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact (k.2 _ _).trans (by rw [h.2,mul_assoc])

variable {Λ a b a' b' : ℝ} {d d' : OrbitData}
  (p : Norm.Frame Λ a b d) (t : Norm.Frame Λ a' b' d')
  {x : E} {f : E → E}

theorem normalize_pull (hx : ξ x ∈ Ioo a b) :
    Pull (Norm.metric d p.c) (field p.space) (-Λ) x p.change :=
  ⟨p.smooth_pair.1.contDiffAt.of_le (by simp),p.pullback hx⟩

theorem original_mem (hx : x ∈ band) : ξ (p.undo x) ∈ Ioo a b :=
  (p.maps _).mp (by rwa [p.right_inverse])

theorem undo_pull (hx : x ∈ band) :
    Pull (field p.space) (Norm.metric d p.c) (-Λ)⁻¹ x p.undo := by
  have pair := p.smooth_pair
  have df := (pair.1.differentiable (by simp) (p.undo x)).hasFDerivAt
  have dg := (pair.2.differentiable (by simp) x).hasFDerivAt
  have eq := (df.comp x dg).unique ((hasFDerivAt_id (𝕜:=ℝ) x).congr_of_eventuallyEq
    (Eventually.of_forall (fun z => p.right_inverse z)))
  have e (u : E) : D p.change (p.undo x) (D p.undo x u) = u := DFunLike.congr_fun eq u
  refine ⟨pair.2.contDiffAt.of_le (by simp),fun y z => ?_⟩
  have m := p.pullback (original_mem p hx) (D p.undo x y) (D p.undo x z)
  rw [e,e,p.right_inverse] at m
  rw [field,m,inv_mul_cancel_left₀ (neg_ne_zero.mpr p.neg.ne)]

theorem raw_pull (hx : x ∈ band) (hf : f x ∈ band)
    (h : Pull (Norm.metric d p.c) (Norm.metric d' t.c) 1 (p.undo x)
      (t.undo ∘ f ∘ p.change)) : Pull (field p.space) (field t.space) 1 x f := by
  have k : ξ ((t.undo ∘ f ∘ p.change) (p.undo x)) ∈ Ioo a' b' := by
    simpa only [Function.comp_apply,p.right_inverse] using original_mem t hf
  have eq := ((undo_pull p hx).trans h).trans (normalize_pull t k)
  have e : t.change ∘ (t.undo ∘ f ∘ p.change) ∘ p.undo = f := by
    funext y
    simp only [Function.comp_apply,p.right_inverse,t.right_inverse]
  rwa [e,one_mul,mul_inv_cancel₀ (neg_ne_zero.mpr p.neg.ne)] at eq

theorem normal_pull (hx : ξ x ∈ Ioo a b) (hf : ξ (f x) ∈ Ioo a' b')
    (h : Pull (field p.space) (field t.space) 1 (p.change x)
      (t.change ∘ f ∘ p.undo)) : Pull (Norm.metric d p.c) (Norm.metric d' t.c) 1 x f := by
  have k : (t.change ∘ f ∘ p.undo) (p.change x) ∈ band := by
    simpa only [Function.comp_apply,p.left_inverse] using (t.maps _).mpr hf
  have eq := ((normalize_pull p hx).trans h).trans (undo_pull t k)
  have e : t.undo ∘ (t.change ∘ f ∘ p.undo) ∘ p.change = f := by
    funext y
    simp only [Function.comp_apply,p.left_inverse,t.left_inverse]
  rwa [e,one_mul,inv_mul_cancel₀ (neg_ne_zero.mpr p.neg.ne)] at eq

#print axioms Pull.trans
#print axioms undo_pull
#print axioms raw_pull
#print axioms normal_pull
end PC3461.Orbit
end
