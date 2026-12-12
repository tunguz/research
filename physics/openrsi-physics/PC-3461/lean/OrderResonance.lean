import OrderLimitCrossing

/- On the regular closure the extended order is locally constant.
At a Kerr point approached from the non-affine locus it counts
the simple zeros of a nontrivial smooth Sturm mode. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


namespace Oscillation
variable {u : Root}

theorem locations (b : u ∈ regularClosure) :
    (positions u).Finite ∧ ∃ g : ℝ → Triple → ℝ,
      (∀ t ∈ positions u, AnalyticAt ℝ (g t) u.val ∧ g t u.val=t) ∧
      ∀ᶠ v in 𝓝 u, v ∈ regularClosure →
        BijOn (fun t => g t v.val) (positions u) (positions v) := by
  choose g a d e using branch b
  choose U V op m ov n c using fun t => mem_nhds_prod_iff'.mp (e t)
  obtain ⟨s,f⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).elim_finite_subcover U op
    (fun t _ => mem_iUnion.mpr ⟨t,m t⟩)
  have r : ∀ᶠ v in 𝓝 u, v ∈ regularClosure →
      SurjOn (fun t => g t v.val) (positions u) (positions v) := by
    have h : ∀ᶠ v in 𝓝 u, ∀ t ∈ s, v ∈ V t :=
      (eventually_all_finset s).mpr fun t _ => (ov t).eventually_mem (n t)
    filter_upwards [h] with v hv bv x hx
    obtain ⟨t,i,j⟩ := mem_iUnion₂.mp (f (Ioo_subset_Icc_self hx.1))
    have k := (c t (show (x,v) ∈ U t ×ˢ V t from ⟨j,hv _ i⟩) bv).mp hx
    exact ⟨t,k.1,k.2.symm⟩
  have fin : (positions u).Finite := by
    apply s.finite_toSet.subset
    intro x hx
    obtain ⟨t,i,j⟩ := mem_iUnion₂.mp (f (Ioo_subset_Icc_self hx.1))
    have k := (c t (show (x,u) ∈ U t ×ˢ V t from ⟨j,n t⟩) b).mp hx
    have l : x=t := k.2.trans (d t)
    exact l.symm ▸ i
  have h (t : ℝ) : ContinuousAt (fun y : Root => g t y.val) u :=
    (a t).continuousAt.comp continuous_subtype_val.continuousAt
  have p : ∀ᶠ v in 𝓝 u, ∀ t ∈ positions u, v ∈ regularClosure → g t v.val ∈ positions v := by
    apply fin.eventually_all.mpr
    intro t ht
    have q : g t u.val ∈ U t := by rw [d]; exact m _
    filter_upwards [(h t).eventually ((op t).eventually_mem q),
      (ov t).eventually_mem (n t)] with v j k bv
    exact (c t (show (g t v.val,v) ∈ U t ×ˢ V t from ⟨j,k⟩) bv).mpr ⟨ht,rfl⟩
  have l : ∀ᶠ v in 𝓝 u, ∀ t ∈ positions u, ∀ y ∈ positions u, g t v.val=g y v.val → t=y := by
    apply fin.eventually_all.mpr
    intro t _
    apply fin.eventually_all.mpr
    intro y _
    by_cases j : t=y
    · exact Eventually.of_forall fun _ _ => j
    have k : g t u.val - g y u.val ≠ 0 := by rwa [d,d,sub_ne_zero]
    filter_upwards [((h t).sub (h y)).eventually (isOpen_ne.eventually_mem k)] with v e
    exact fun m => False.elim (e (sub_eq_zero.mpr m))
  refine ⟨fin,g,fun t _ => ⟨a t,d t⟩,?_⟩
  filter_upwards [p,l,r] with v m i j bv
  exact ⟨fun _ ht => m _ ht bv,fun _ ht _ hy => i _ ht _ hy,j bv⟩

theorem agreement (h : nonlinear u) : positions u=zeros u := by
  ext t
  by_cases i : t ∈ Ioo (0:ℝ) 1
  · have m := Ioo_subset_Icc_self (scaled_interior u i)
    have d : defect u≠0 := sub_ne_zero.mpr h
    simp only [positions,zeros,mem_ofPred_eq,sample,value,clip_eq (Ioo_subset_Icc_self i),
      weighted_live h m,mode,div_eq_zero_iff,d,(pg u m).ne',or_false]
  exact iff_of_false (fun m => i m.1) (fun m => i m.1)

theorem physical (u : Root) : BijOn (fun t => t*extent u) (positions u)
    {x ∈ Ioo 0 (extent u) | weighted u x=0} := by
  refine ⟨fun _ h => ⟨scaled_interior u h.1,h.2⟩,fun _ _ _ _ e => mul_right_cancel₀ (pos u).ne' e,?_⟩
  intro x hx
  have m := div_mul_cancel₀ x (pos u).ne'
  exact ⟨x/extent u,⟨⟨div_pos hx.1.1 (pos u),(div_lt_one (pos u)).mpr hx.1.2⟩,
    by rw [sample,m]; exact hx.2⟩,m⟩

end Oscillation

open scoped ContDiff

def index (u : Root) := (Oscillation.positions u).ncard
def Resonant (u : Root) (n : ℕ) :=
  ∃ W : ℝ → ℝ, ContDiffOn ℝ ∞ W (segment u) ∧ W 0≠0 ∧ W (extent u)≠0 ∧
    (∀ x ∈ Ioo 0 (extent u), HasDerivAt (fun y => area u y ^ 4 * deriv W y)
      ((6-28*warp u x)*area u x ^ 3 * W x) x) ∧
    (∀ x ∈ Ioo 0 (extent u), W x=0 → deriv W x≠0) ∧
    {x ∈ Ioo 0 (extent u) | W x=0}.Finite ∧ {x ∈ Ioo 0 (extent u) | W x=0}.ncard=n

variable {u : Root}

theorem index_live (h : nonlinear u) : index u=order u := by
  rw [index,Oscillation.agreement h,order]

theorem index_near (b : u ∈ regularClosure) :
    ∀ᶠ v in 𝓝 u, v ∈ regularClosure → index v=index u := by
  obtain ⟨_,_,_,e⟩ := Oscillation.locations b
  exact e.mono fun _ j h => (j h).ncard_eq.symm

theorem index_reverse (b : u ∈ regularClosure) : index (swap u)=index u := by
  have := approaching b
  have a := (index_near b).filter_mono (show approach u ≤ 𝓝 u from nhdsWithin_le_nhds)
  have s := ((swap_cont.tendsto u).eventually (index_near (reverse_closure b))).filter_mono
    (show approach u ≤ 𝓝 u from nhdsWithin_le_nhds)
  obtain ⟨v,⟨j,q⟩,n⟩ := ((a.and s).and (show ∀ᶠ v in approach u, nonlinear v from
    self_mem_nhdsWithin)).exists
  rw [← q (inside (nonlinear_reverse n)),← j (inside n),index_live (nonlinear_reverse n),
    index_live n,swap_invariant]

theorem limit_obstruction (b : u ∈ regularClosure) :
    Resonant u (index u) ∧ ∀ᶠ v in 𝓝 u, nonlinear v → order v=index u := by
  have p := Oscillation.physical u
  exact ⟨⟨weighted u,smooth_weighted b,(limit_ends b).1,(limit_ends b).2,
    fun _ i => limit_sturm b i,fun _ i => Oscillation.simple b i,
    p.finite_iff_finite.mp (Oscillation.locations b).1,p.ncard_eq.symm⟩,
    (index_near b).mono (fun _ e n => (index_live n).symm.trans (e (inside n)))⟩

#print axioms Oscillation.locations
#print axioms index_near
#print axioms index_reverse
#print axioms limit_obstruction
end PC3461.Nodal
end
