import ConeAmbient
import BaseRigid

/- Global homogeneous rigidity without a prescribed lift or
invariance of the axes. The cone maps act on S³ after conjugating
the second coordinate. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Cone
open Global Hopf AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {μ j : ℝ} {φ : Spacetime q ≃ₜ Spacetime w}

theorem normal_pos (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    ∃ (c d : ℝ) (U : Endo) (h : Unitary U 1), c ≠ 0 ∧
      ∀ (V R : ℝ) (z : S3), φ (V,R,orbit q z) = (c*V+d,R/c,descend w U h z) := by
  obtain ⟨c,d,nc,base,diff⟩ := Base.rigid ha hb eq
  obtain ⟨U,h,reg⟩ := glue (j:=1) ha ma hb φ (by
    intro x hx
    obtain ⟨s,f,hx',iso,rep⟩ := eq x hx.1 hx.2
    exact ambientPatch ha hb ma mb iso hx' rep (diff s f iso rep))
  refine ⟨c,d,U,h,nc,?_⟩
  intro V R z
  have e := base (V,R,orbit q z)
  exact Prod.ext e.1 (Prod.ext e.2 (extend h ha reg _ z rfl))

theorem normal (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    ∃ (c d j : ℝ) (U : Endo) (h : Unitary U j), c ≠ 0 ∧
      ∀ (V R : ℝ) (z : S3), φ (V,R,orbit q z) = (c*V+d,R/c,descend w U h z) := by
  obtain ⟨c,d,U,h,nc,y⟩ := normal_pos ha hb ma mb eq
  exact ⟨c,d,1,U,h,nc,y⟩

theorem labels (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    m = n ∧ (HEq w q ∨ HEq w q⁻¹) := by
  obtain ⟨c,d,j,U,h,_,form⟩ := normal ha hb ma mb eq
  apply deck_labels h
  intro z y
  have e := φ.injective.eq_iff (a := (0,0,orbit q z)) (b := (0,0,orbit q y))
  rw [form,form] at e
  simpa only [Prod.mk.injEq,true_and,descend,Function.comp_apply] using e.symm

theorem constant_pair (ha : Twisted a) (hb : Twisted b) (flat : ¬ Varying a)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    ∃ μ, Homogeneous a.K μ a.G a.P a.Q ∧ Homogeneous b.K μ b.G b.P b.Q := by
  obtain ⟨μ,f⟩ := not_not.mp flat
  have j0 : (0:ℝ) ∈ J := by constructor <;> norm_num
  obtain ⟨x,hx⟩ := (common_connected ha hb φ).1.nonempty
  obtain ⟨_,_,_,iso,_⟩ := eq x hx.1 hx.2
  obtain ⟨_,u,sg,same,_⟩ := Global.rigid iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  have ma := homogeneous a.model j0 ((isOpen_Ioo.eventually_mem j0).mono
    (fun x hy => f x (Ioo_subset_Icc_self hy)))
  refine ⟨μ,ma,homogeneous b.model j0 ?_⟩
  filter_upwards [isOpen_Ioo.eventually_mem j0] with y hy
  have h : u*y ∈ I := Ioo_subset_Icc_self (sign_maps sg hy)
  have e := (same _ h).1.trans (f _ h)
  rwa [← mul_assoc,← sq,sg,one_mul] at e

theorem both (ma : Homogeneous a.K μ a.G a.P a.Q)
    (mb : Homogeneous b.K μ b.G b.P b.Q) {u : ℝ} (sg : u^2 = 1) :
    Same u a.G a.P a.Q b.G b.P b.Q := by
  intro x hx
  have h : u*x ∈ I := by
    rcases sq_eq_one_iff.mp sg with e|e <;> rw [e] <;> constructor <;> linarith [hx.1,hx.2]
  obtain ⟨g,p,r⟩ := ma.2 x hx
  obtain ⟨g',p',r'⟩ := mb.2 _ h
  rw [mul_pow,sg,one_mul] at r'
  exact ⟨g'.trans g.symm,p'.trans p.symm,r'.trans r.symm⟩

theorem necessity (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) :
    m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  by_cases hv : Varying a
  · exact Global.necessary ha hb hv eq
  obtain ⟨μ,ma,mb⟩ := constant_pair ha hb hv eq
  obtain ⟨e,lab⟩ := labels ha hb ma mb eq
  refine ⟨e,ma.1.trans mb.1.symm,?_⟩
  rcases lab with l|l
  · exact ⟨1,by norm_num,both ma mb (by norm_num),by norm_num [swap]; exact l⟩
  exact ⟨-1,by norm_num,both ma mb (by norm_num),by norm_num [swap]; exact l⟩

#print axioms normal_pos
#print axioms normal
#print axioms labels
#print axioms constant_pair
#print axioms both
#print axioms necessity
end PC3461.Cone
end
