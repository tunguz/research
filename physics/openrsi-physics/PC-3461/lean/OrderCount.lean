import OrderCrossing

/- A finite cover of the comparison interval controls all zeros,
including possible additional ones away from the original zero set.
The individual locations vary as analytic functions, restricted to
the admissible domain. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {u : Root}

private theorem branch (h : nonlinear u) (t : ℝ) :
    ∃ g : Triple → ℝ, AnalyticAt ℝ g u.val ∧ g u.val=t ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), p.1 ∈ zeros p.2 ↔ t∈zeros u ∧ p.1=g p.2.val := by
  by_cases b : t∈zeros u
  · obtain ⟨g,d,i,e⟩ := crossing h b
    exact ⟨g,d,i,e.mono fun _ q => q.trans (and_iff_right b).symm⟩
  refine ⟨fun _ => t,analyticAt_const,rfl,?_⟩
  by_cases m : t ∈ Icc (0:ℝ) 1
  · have k : value u t ≠ 0 := fun e => b (endpoint h m e)
    filter_upwards [(value_cont.continuousAt (x:=(t,u))).eventually
      (isOpen_ne.eventually_mem k)] with p l
    exact iff_of_false (fun i => l i.2) (fun i => b i.1)
  have c : ContinuousAt (@Prod.fst ℝ Root) (t,u) := continuous_fst.continuousAt
  filter_upwards [c.eventually (isClosed_Icc.isOpen_compl.eventually_mem
    (show t ∈ (Icc (0:ℝ) 1)ᶜ from m))] with p l
  exact iff_of_false (fun i => l (Ioo_subset_Icc_self i.1)) (fun i => b i.1)

theorem locations (h : nonlinear u) :
    (zeros u).Finite ∧ ∃ g : ℝ → Triple → ℝ,
      (∀ t ∈ zeros u, AnalyticAt ℝ (g t) u.val ∧ g t u.val=t) ∧
      ∀ᶠ v in 𝓝 u, BijOn (fun t => g t v.val) (zeros u) (zeros v) := by
  choose g a d e using branch h
  choose U V op m ov n c using fun t => mem_nhds_prod_iff'.mp (e t)
  obtain ⟨s,f⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).elim_finite_subcover U op
    (fun t _ => mem_iUnion.mpr ⟨t,m t⟩)
  have r : ∀ᶠ v in 𝓝 u, SurjOn (fun t => g t v.val) (zeros u) (zeros v) := by
    have b : ∀ᶠ v in 𝓝 u, ∀ t ∈ s, v ∈ V t :=
      (eventually_all_finset s).mpr fun t _ => (ov t).eventually_mem (n t)
    filter_upwards [b] with v hv x hx
    obtain ⟨t,i,j⟩ := mem_iUnion₂.mp (f (Ioo_subset_Icc_self hx.1))
    have k := (c t (show (x,v) ∈ U t ×ˢ V t from ⟨j,hv _ i⟩)).mp hx
    exact ⟨t,k.1,k.2.symm⟩
  have fin : (zeros u).Finite := by
    apply s.finite_toSet.subset
    intro x hx
    obtain ⟨t,i,j⟩ := mem_iUnion₂.mp (f (Ioo_subset_Icc_self hx.1))
    have k := (c t (show (x,u) ∈ U t ×ˢ V t from ⟨j,n t⟩)).mp hx
    have l : x=t := k.2.trans (d t)
    exact l.symm ▸ i
  have b (t : ℝ) : ContinuousAt (fun y : Root => g t y.val) u :=
    (a t).continuousAt.comp continuous_subtype_val.continuousAt
  have p : ∀ᶠ v in 𝓝 u, ∀ t ∈ zeros u, g t v.val ∈ zeros v := by
    apply fin.eventually_all.mpr
    intro t ht
    have q : g t u.val ∈ U t := by rw [d]; exact m _
    filter_upwards [(b t).eventually ((op t).eventually_mem q),
      (ov t).eventually_mem (n t)] with v j k
    exact (c t (show (g t v.val,v) ∈ U t ×ˢ V t from ⟨j,k⟩)).mpr ⟨ht,rfl⟩
  have l : ∀ᶠ v in 𝓝 u, ∀ t ∈ zeros u, ∀ y ∈ zeros u, g t v.val=g y v.val → t=y := by
    apply fin.eventually_all.mpr
    intro t _
    apply fin.eventually_all.mpr
    intro y _
    by_cases j : t=y
    · exact Eventually.of_forall fun _ _ => j
    have k : g t u.val - g y u.val ≠ 0 := by rwa [d,d,sub_ne_zero]
    filter_upwards [((b t).sub (b y)).eventually (isOpen_ne.eventually_mem k)] with v e
    exact fun m => False.elim (e (sub_eq_zero.mpr m))
  refine ⟨fin,g,fun t _ => ⟨a t,d t⟩,?_⟩
  filter_upwards [p,l,r] with v m i j
  exact ⟨fun _ ht => m _ ht,fun _ ht _ hy => i _ ht _ hy,j⟩

def order (u : Root) : ℕ := (zeros u).ncard

theorem stable (h : nonlinear u) : ∀ᶠ v in 𝓝 u, order v=order u := by
  obtain ⟨_,_,_,e⟩ := locations h
  exact e.mono fun _ j => j.ncard_eq.symm

#print axioms locations
#print axioms stable
end PC3461.Nodal
end
