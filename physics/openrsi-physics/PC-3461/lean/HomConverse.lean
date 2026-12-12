import HomMetric

/- Full equivalence for a specified homogeneous homeomorphism. The
linear representative must be unitary in the Hopf coordinates since
the global affine base action has positive Jacobian. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Cone
open Global Hopf AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {μ c d : ℝ} {U : Endo} {φ : Spacetime q ≃ₜ Spacetime w}

theorem converse (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (h : Unitary U 1) (nc : c ≠ 0)
    (form : ∀ (V R : ℝ) (z : S3), φ (V,R,orbit q z) = (c*V+d,R/c,descend w U h z)) :
    Overlap a b (projection a q) (projection b w) φ := by
  apply Preserves.overlap fa fb ha hb
  intro x hx f cf hf rep
  obtain ⟨N,un,e⟩ := representative h form hx cf hf rep
  have sm := smooth_rep hb mb hx cf hf e
  exact ⟨sm,Hom.polarize fa fb hx hf (Hom.quadratic fa fb ha hb ma mb nc un hx hf
    (sm.differentiableAt (by norm_num)) e)⟩

theorem iff_normal (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q) :
    Overlap a b (projection a q) (projection b w) φ ↔
      ∃ (c d : ℝ) (U : Endo) (h : Unitary U 1), c ≠ 0 ∧
        ∀ (V R : ℝ) (z : S3), φ (V,R,orbit q z) = (c*V+d,R/c,descend w U h z) := by
  refine ⟨normal_pos ha hb ma mb,?_⟩
  rintro ⟨_,_,_,h,nc,form⟩
  exact converse fa fb ha hb ma mb h nc form

#print axioms converse
#print axioms iff_normal
end PC3461.Cone
end
