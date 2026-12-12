import SturmTransition

/- Count the ordered affine resonances at fixed K. The two distinct
ordered solutions for a subcritical K are opposite endpoints of one
profile. At the transition they merge at the homogeneous seed. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {n : ℕ} {u : Root} {K t : ℝ}

def fiber (n : ℕ) (K : ℝ) : Set Root :=
  {x : Root | ¬Nodal.nonlinear x ∧ Nodal.Resonant x n ∧ x.val.2.2=K}

theorem attached_spin (y : tilts n) : (attached n y).val.2.2=spinAt n y.val :=
  add_zero _

theorem attached_coords (y : tilts n) : coords (attached n y).val=(graph n y.val,y.val,0) :=
  (in_graph y.property).1.coords_param 0

theorem attached_injective (n : ℕ) : Function.Injective (attached n) := by
  intro y z e
  have i := attached_coords y
  rw [e,attached_coords] at i
  exact Subtype.ext (congrArg (fun x : Triple => x.2.1) i.symm)

theorem attached_swap (y : tilts n) :
    swap (attached n y)=attached n ⟨-y.val,lower_tilt y.property (abs_neg y.val).le⟩ := by
  have h := (in_graph y.property).1
  obtain ⟨g,p,s⟩ := model_start h zero_lt_one
  obtain ⟨a,c,_⟩ := model_finish h zero_lt_one
  have e : other (attached n y)=(nearG (graph n y.val) (-y.val),nearP (graph n y.val) (-y.val)) := by
    refine (unique_end _).unique (exchange _) ?_
    rw [attached_spin,spinAt]
    exact ⟨spinAt_pos y.property,_,_,_,_,affine_system h zero_lt_one,s,Prod.ext g p,Prod.ext a c⟩
  apply Subtype.ext
  simp only [swap,e]
  simp only [attached,even y.property,param,spin_neg]

theorem attached_zero (n : ℕ) : attached n ⟨0,_,homogeneous n⟩=Sturm.seed n := by
  apply Subtype.ext
  exact (congrArg (fun b => param b 0 0) (homogeneous n).graph).trans (seed_coords n).2.symm

theorem fiber_iff : u ∈ fiber n K ↔ ∃ y : tilts n, attached n y=u ∧ spinAt n y.val=K := by
  constructor
  · rintro ⟨k,r,l⟩
    have h : u ∈ range (attached n) := by rw [attached_range]; exact ⟨k,r⟩
    obtain ⟨y,rfl⟩ := h
    exact ⟨y,rfl,(attached_spin _).symm.trans l⟩
  rintro ⟨y,rfl,l⟩
  have h : attached n y ∈ range (attached n) := mem_range_self y
  rw [attached_range] at h
  exact ⟨h.1,h.2,(attached_spin _).trans l⟩

theorem fiber_empty (h : K≤0 ∨ Sturm.level n<K) : fiber n K=∅ := by
  apply eq_empty_of_forall_notMem
  intro x i
  obtain ⟨y,_,rfl⟩ := fiber_iff.mp i
  exact h.elim (not_le.mpr (spinAt_pos y.property)) (not_lt.mpr (spinAt_max y.property).1)

theorem fiber_peak (n : ℕ) : fiber n (Sturm.level n)={Sturm.seed n} := by
  ext x
  rw [fiber_iff,mem_singleton_iff]
  constructor
  · rintro ⟨y,rfl,h⟩
    have e : y=⟨0,_,homogeneous n⟩ := Subtype.ext ((spinAt_max y.property).2.mp h)
    rw [e,attached_zero]
  rintro rfl
  exact ⟨_,attached_zero n,spinAt_zero n⟩

theorem fiber_pair (p : 0<K) (q : K<Sturm.level n) :
    ∃ u, u≠swap u ∧ fiber n K={u,swap u} := by
  obtain ⟨y,⟨h,i⟩,e⟩ := unique_tilt p q
  let v : tilts n := ⟨y,on_half (Ioo_subset_Ico_self h)⟩
  let w : tilts n := ⟨-y,lower_tilt v.property (abs_neg y).le⟩
  have l : swap (attached n v)=attached n w := attached_swap v
  refine ⟨attached n v,?_⟩
  rw [l]
  constructor
  · intro d
    have z : y= -y := congrArg Subtype.val (attached_injective n d)
    linarith [h.1]
  ext z
  rw [fiber_iff,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨x,rfl,m⟩
    have k : x.val≠0 := fun j => q.ne ((m.symm.trans (congrArg (spinAt n) j)).trans (spinAt_zero n))
    have a : |x.val|=y := e _ ⟨⟨abs_pos.mpr k,tilts_iff.mp x.property⟩,(spinAt_abs x.property).trans m⟩
    rcases le_total 0 x.val with b|b
    · exact Or.inl (congrArg (attached n) (Subtype.ext ((abs_of_nonneg b).symm.trans a)))
    exact Or.inr (congrArg (attached n) (Subtype.ext (by
      change x.val= -y
      rw [← a,abs_of_nonpos b,neg_neg])))
  rintro (rfl|rfl)
  · exact ⟨v,rfl,i⟩
  exact ⟨w,rfl,(spinAt_neg v.property).trans i⟩

theorem fiber_range : (fiber n K).Nonempty ↔ K ∈ Ioc 0 (Sturm.level n) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,_,rfl⟩ := fiber_iff.mp h
    exact ⟨spinAt_pos y.property,(spinAt_max y.property).1⟩
  rintro ⟨p,q⟩
  rcases q.eq_or_lt with rfl|l
  · rw [fiber_peak]; exact singleton_nonempty _
  obtain ⟨x,_,e⟩ := fiber_pair p l
  rw [e]
  exact insert_nonempty _ _

theorem fiber_count (n : ℕ) (K : ℝ) :
    (fiber n K).ncard=if 0<K ∧ K<Sturm.level n then 2 else if K=Sturm.level n then 1 else 0 := by
  split
  · next h =>
      obtain ⟨x,d,e⟩ := fiber_pair h.1 h.2
      rw [e,ncard_pair d]
  next h =>
    split
    · next e => rw [e,fiber_peak,ncard_singleton]
    next g =>
      have l : K≤0 ∨ Sturm.level n<K :=
        or_iff_not_imp_left.mpr (fun p => lt_of_le_of_ne (not_lt.mp (fun z =>
          h ⟨not_le.mp p,z⟩)) (Ne.symm g))
      rw [fiber_empty l,ncard_empty]

#print axioms attached_swap
#print axioms fiber_peak
#print axioms fiber_pair
#print axioms fiber_range
#print axioms fiber_count
end PC3461.Bifurcation
end
