import ThroatContinuation

/- A section cannot disappear into the target axes. If it did,
a tube of nearby entire sections would miss a fixed regular target
angle. A nearby section with a common regular point maps onto every
angle by continuation, giving a contradiction. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry Cone

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {X Y μ : ℝ} {φ : Map q w}

theorem constant_pair (ha : Twisted a) (hb : Twisted b) (flat : ¬ Varying a)
    (loc : Local a b φ) (src : Complete φ X Y) :
    ∃ μ, Homogeneous a.K μ a.G a.P a.Q ∧ Homogeneous b.K μ b.G b.P b.Q := by
  obtain ⟨μ,f⟩ := not_not.mp flat
  have j0 : (0:ℝ) ∈ J := by constructor <;> norm_num
  obtain ⟨_,_,s,⟨x,hx,rfl,rfl,reg⟩,_⟩ := nearby ha hb φ.open_source src (Subset.refl _)
  obtain ⟨_,_,_,iso,_⟩ := loc x hx (s _) reg
  obtain ⟨_,u,sg,same,_⟩ := Global.rigid iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  have ma := homogeneous a.model j0 ((isOpen_Ioo.eventually_mem j0).mono
    (fun x hy => f x (Ioo_subset_Icc_self hy)))
  refine ⟨μ,ma,homogeneous b.model j0 ?_⟩
  filter_upwards [isOpen_Ioo.eventually_mem j0] with y hy
  have h : u*y ∈ I := Ioo_subset_Icc_self (sign_maps sg hy)
  have e := (same _ h).1.trans (f _ h)
  rwa [← mul_assoc,← sq,sg,one_mul] at e

theorem from_angle (ha : Twisted a) (hb : Twisted b) (src : Complete φ X Y)
    (y : Horizon q) (hit : (φ (X,Y,y)).2.2 = orbit w (ang b 0)) :
    Meets a b φ X Y := by
  have reg : φ (X,Y,y) ∈ projection b w '' band := by
    let z := φ (X,Y,y)
    change (z.1,z.2.1,z.2.2) ∈ _
    rw [show z.2.2 = _ from hit]
    exact (regular_iff b hb w _ _ _ (v 0) (r 0)).mpr ⟨0,origin,rfl⟩
  let p : E := (X,Y,0)
  have cl : (X,Y,y) ∈ closure (projection a q '' slice p) := by
    rw [filled ha]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,hz,x,hx,rfl⟩ := mem_closure_iff_nhds.mp cl _
    ((φ.continuousAt (src y)) ((ambient hb w).isOpen.mem_nhds reg))
  have e := memV.mp hx.2
  rw [map_sub,sub_eq_zero,map_sub,sub_eq_zero] at e
  exact ⟨x,hx.1,e.1,e.2,hz⟩

theorem single (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (loc : Local a b φ) (src : Complete φ X Y) (hit : Meets a b φ X Y) :
    ∃ (V R j : ℝ) (U : Endo) (h : Unitary U j), j^2=1 ∧
      ∀ z : S3, φ (X,Y,orbit q z) = (V,R,descend w U h z) := by
  obtain ⟨x,hx,rfl,rfl,reg⟩ := hit
  obtain ⟨V,R,j,U,h,sg,eq⟩ := patch ha hb ma mb loc src hx reg
  exact ⟨V,R,j,U,h,sg,Throat.extend ha src (propagate ha hb ma mb loc src hx reg eq)⟩

theorem meets (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (loc : Local a b φ) (src : Complete φ X Y) : Meets a b φ X Y := by
  by_contra miss
  let A := φ.source ∩ φ ⁻¹' {y | y.2.2 ≠ orbit w (ang b 0)}
  have op : IsOpen A := φ.continuousOn.isOpen_inter_preimage φ.open_source
    (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have m (y : Horizon q) : (X,Y,y) ∈ A :=
    ⟨src _,fun e => miss (from_angle ha hb src y e)⟩
  obtain ⟨V,R,s,hit,avoid⟩ := nearby (φ:=φ) ha hb op m inter_subset_left
  obtain ⟨V',R',j,U,h,_,eq⟩ := single ha hb ma mb loc s hit
  obtain ⟨z,hz⟩ := (action_bijective U h).2 (ang b 0)
  apply (avoid (orbit q z)).2
  rw [eq]
  exact congrArg (orbit w) hz

theorem homogeneous_leaf (ha : Twisted a) (hb : Twisted b) (flat : ¬ Varying a)
    (loc : Local a b φ) (src : Complete φ X Y) :
    ∃ (V R j : ℝ) (U : Endo) (h : Unitary U j), j^2=1 ∧
      ∀ z : S3, φ (X,Y,orbit q z) = (V,R,descend w U h z) := by
  obtain ⟨μ,ma,mb⟩ := constant_pair ha hb flat loc src
  exact single ha hb ma mb loc src (meets ha hb ma mb loc src)

theorem constant_labels (ha : Twisted a) (hb : Twisted b) (flat : ¬ Varying a)
    (loc : Local a b φ) (src : Complete φ X Y) :
    m = n ∧ (HEq w q ∨ HEq w q⁻¹) := by
  obtain ⟨V,R,j,U,h,_,eq⟩ := homogeneous_leaf ha hb flat loc src
  apply deck_labels h
  intro z y
  have e := φ.injOn.eq_iff (src (orbit q z)) (src (orbit q y))
  rw [eq,eq] at e
  simpa only [Prod.mk.injEq,true_and,descend,Function.comp_apply] using e.symm

#print axioms constant_pair
#print axioms meets
#print axioms homogeneous_leaf
#print axioms constant_labels
end PC3461.Throat
end
