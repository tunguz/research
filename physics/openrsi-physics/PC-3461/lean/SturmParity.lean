import SturmEnergy

/- For an even potential reflection is a second regular solution and
its Wronskian with the original vanishes. Nodes away from zero occur
in pairs. At the center, consecutive nodal counts therefore give
orthogonal Cauchy data. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {U V f j g k : ℝ → ℝ} {x : ℝ}

theorem Equation.cross_d (a : Equation V f j) (b : Equation U g k) (i : x ∈ Global.J) :
    HasDerivAt (cross f j g k) ((V x-U x)*f x*g x) x := by
  refine (((a.first _ i).fun_mul (b.second _ i)).fun_sub
    ((a.second _ i).fun_mul (b.first _ i))).congr_deriv ?_
  ring

theorem Equation.cross_c (a : Equation V f j) (b : Equation U g k) :
    ContinuousOn (cross f j g k) Global.I :=
  (a.c.mul b.d).sub (a.d.mul b.c)

theorem Equation.flip (a : Equation V f j) (e : ∀ x, V (-x)=V x) :
    Equation V (reflect f) (opposite j) := by
  have c : ContinuousOn (fun y => -y) Global.I := by fun_prop
  have m : MapsTo (fun y => -y) Global.I Global.I := by
    intro y i
    constructor <;> linarith [i.1,i.2]
  refine ⟨a.c.comp c m,(a.d.comp c m).neg,?_,?_⟩
  · intro y i
    exact ((a.first _ (neg_in i)).comp y (hasDerivAt_id' y).neg).congr_deriv
      (by unfold opposite; ring)
  intro y i
  refine ((a.second _ (neg_in i)).comp y (hasDerivAt_id' y).neg).neg.congr_deriv ?_
  rw [e,reflect]
  ring

theorem Dirichlet.symmetry (a : Dirichlet V f j) (e : ∀ x, V (-x)=V x) (i : x ∈ Global.J) :
    f x * j (-x)+j x*f (-x)=0 := by
  have b := a.toEquation.flip e
  have q : Icc (-1:ℝ) x ⊆ Global.I := Icc_subset_Icc_right i.2.le
  obtain ⟨_,_,w⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) i.1
    ((a.toEquation.cross_c b).mono q) (by
      intro y l
      simpa using a.toEquation.cross_d b (show y ∈ Global.J from ⟨l.1,l.2.trans i.2⟩))
  have k := (div_eq_zero_iff.mp w.symm).resolve_right (sub_ne_zero.mpr i.1.ne')
  simp only [cross,reflect,opposite,a.left,zero_mul,sub_zero] at k
  linear_combination -k

theorem node_parity (S : Set ℝ) (k : S.Finite) (e : ∀ y ∈ S, -y ∈ S) :
    Even S.ncard ↔ 0 ∉ S := by
  let L := S ∩ Iio 0
  let R := S ∩ Ioi 0
  have l : L.Finite := k.inter_of_left _
  have r : R.Finite := k.inter_of_left _
  have v : BijOn (fun y => -y) L R := by
    refine ⟨fun y i => ⟨e _ i.1,show (0:ℝ)< -y from neg_pos.mpr i.2⟩,fun _ _ _ _ i => neg_injective i,?_⟩
    intro y i
    exact ⟨-y,⟨e _ i.1,show -y<(0:ℝ) from neg_lt_zero.mpr i.2⟩,neg_neg y⟩
  have d : Disjoint L R :=
    disjoint_left.mpr fun _ a b => (show _ < (0:ℝ) from a.2).not_ge (le_of_lt b.2)
  have q : (L ∪ R).ncard=R.ncard+R.ncard := by rw [ncard_union_eq d l r,v.ncard_eq]
  by_cases p : 0 ∈ S
  · have m : S=insert 0 (L ∪ R) := by
      ext y
      simp only [L,R,mem_insert_iff,mem_union,mem_inter_iff,mem_Iio,mem_Ioi]
      rcases lt_trichotomy y 0 with t|rfl|t
      · simp [t,t.not_gt,t.ne]
      · simp [p]
      simp [t,t.not_gt,t.ne']
    have o : S.ncard=(L ∪ R).ncard+1 :=
      (congrArg ncard m).trans (ncard_insert_of_notMem (by simp [L,R]) (l.union r))
    rw [o,q,Nat.even_add_one]
    simp [p]
  have m : S=L ∪ R := by
    ext y
    simp only [L,R,mem_union,mem_inter_iff,mem_Iio,mem_Ioi]
    constructor
    · intro j
      rcases (show y≠0 by intro h; exact p (h ▸ j)).lt_or_gt with h|h
      · exact Or.inl ⟨j,h⟩
      exact Or.inr ⟨j,h⟩
    exact fun j => j.elim And.left And.left
  exact iff_of_true ⟨_,(congrArg ncard m).trans q⟩ p

theorem Dirichlet.parity (a : Dirichlet V f j) (c : ContinuousOn V Global.J)
    (e : ∀ x, V (-x)=V x) : Even (nodes f).ncard ↔ f 0≠0 := by
  have l (y : ℝ) (i : y ∈ nodes f) : -y ∈ nodes f := by
    have k := a.symmetry e i.1
    have s := a.size_pos c i.1
    have p : j y≠0 := by intro q; simp [size,i.2,q] at s
    rw [i.2,zero_mul,zero_add] at k
    exact ⟨neg_in i.1,(mul_eq_zero.mp k).resolve_left p⟩
  rw [node_parity _ a.fin l]
  simp [nodes,Global.J]

theorem potential_even (b r x : ℝ) : potential b r (-x)=potential b r x := by
  simp [potential,plus,minus,divisor]

theorem Dirichlet.central (a : Dirichlet V f j) (c : ContinuousOn V Global.J)
    (e : ∀ x, V (-x)=V x) :
    (Even (nodes f).ncard → j 0=0) ∧ (¬Even (nodes f).ncard → f 0=0) := by
  rw [a.parity c e]
  refine ⟨?_,not_not.mp⟩
  intro h
  have p := a.symmetry e (show (0:ℝ) ∈ Global.J by unfold Global.J; norm_num)
  rw [neg_zero] at p
  exact (mul_eq_zero.mp (show f 0*j 0=0 by linarith)).resolve_left h

theorem central_det (a : Dirichlet V f j) (b : Dirichlet U g k)
    (c : ContinuousOn V Global.J) (d : ContinuousOn U Global.J)
    (e : ∀ x, V (-x)=V x) (w : ∀ x, U (-x)=U x)
    (p : (nodes g).ncard=(nodes f).ncard+1) :
    cross f j g k 0 ^ 2=size f j 0*size g k 0 := by
  obtain ⟨l,r⟩ := a.central c e
  obtain ⟨s,t⟩ := b.central d w
  rw [p,Nat.even_add_one] at s t
  unfold cross size
  by_cases h : Even (nodes f).ncard
  · rw [l h,t (not_not.mpr h)]; ring
  rw [r h,s h]; ring

#print axioms Dirichlet.parity
#print axioms central_det
end PC3461.Bifurcation
end
