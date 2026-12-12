import OrderEndpointSigns

/- Crossing parity for a continuous real function with finitely many
simple zeros. This also applies when the two endpoint values are taken
from a one-sided extension. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 30000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


private theorem toggle (A B : Prop) : (¬A ↔ B) ↔ ¬(A ↔ B) := by tauto

section
variable {f : ℝ → ℝ} {a b t : ℝ}

private theorem before (c : Continuous f) (ab : a≤b)
    (nz : ∀ x ∈ Icc a b, f x ≠ 0) : 0<f a ↔ 0<f b := by
  constructor
  · intro h
    by_contra l
    obtain ⟨x,m,z⟩ := intermediate_value_Icc' ab c.continuousOn
      (show (0:ℝ) ∈ Icc (f b) (f a) from ⟨le_of_not_gt l,h.le⟩)
    exact nz x m z
  intro h
  by_contra l
  obtain ⟨x,m,z⟩ := intermediate_value_Icc ab c.continuousOn
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨le_of_not_gt l,h.le⟩)
  exact nz x m z

private theorem cross (atb : t ∈ Ioo a b) (z : f t=0) (d : deriv f t ≠ 0) :
    ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b, (∀ u ∈ Ioc t y, f u≠0) ∧ (0<f x ↔ ¬ 0<f y) := by
  obtain ⟨l,r⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp
    (differentiableAt_of_deriv_ne_zero d).hasDerivAt
  have e (u : ℝ) (m : u≠t) : f u = slope f t u * (u-t) := by
    rw [slope_def_field,z,sub_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr m)]
  have g : ∀ᶠ y in 𝓝 (deriv f t), y≠0 ∧ (0<y ↔ 0<deriv f t) := by
    rcases d.lt_or_gt with k|k
    · exact (eventually_lt_nhds k).mono (fun _ q => ⟨q.ne,iff_of_false q.not_gt k.not_gt⟩)
    exact (eventually_gt_nhds k).mono (fun _ q => ⟨q.ne',iff_of_true q k⟩)
  obtain ⟨x,i,j,k⟩ := ((show ∀ᶠ x in 𝓝[<] t, x∈Ioo a t from
    Ioo_mem_nhdsLT atb.1).and (l.eventually g)).exists
  have h : ∀ᶠ y in 𝓝[>] t, y ∈ Ioo t b ∧ f y≠0 ∧ (0<f y ↔ 0<deriv f t) := by
    filter_upwards [Ioo_mem_nhdsGT atb.2,r.eventually g] with y m n
    exact ⟨m,by rw [e y m.1.ne']; exact mul_ne_zero n.1 (sub_ne_zero.mpr m.1.ne'),
      by rw [e y m.1.ne',mul_pos_iff_of_pos_right (sub_pos.mpr m.1)]; exact n.2⟩
  obtain ⟨y,q,v⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  obtain ⟨m,_,p⟩ := v (right_mem_Ioc.mpr q)
  refine ⟨x,i,y,m,fun _ hy => (v hy).2.1,?_⟩
  rw [e x i.2.ne,p,← k,not_lt]
  have n := sub_neg.mpr i.2
  constructor
  · intro l
    exact le_of_not_gt (fun u => l.not_ge (mul_nonpos_of_nonneg_of_nonpos u.le n.le))
  exact fun u => mul_pos_of_neg_of_neg (lt_of_le_of_ne u j) n

theorem crossing_parity (c : Continuous f) (ab : a<b) (na : f a≠0) (nb : f b≠0)
    (fn : {x ∈ Ioo a b | f x=0}.Finite)
    (simple : ∀ x ∈ Ioo a b, f x=0 → deriv f x≠0) :
    (0<f a ↔ 0<f b) ↔ Even {x ∈ Ioo a b | f x=0}.ncard := by
  generalize he : {x ∈ Ioo a b | f x=0}.ncard=n
  induction n generalizing a with
  | zero =>
    have e := (ncard_eq_zero fn).mp he
    refine iff_of_true (before c ab.le ?_) (by simp)
    intro x i z
    have m : x ∈ {x ∈ Ioo a b | f x=0} :=
      ⟨⟨lt_of_le_of_ne i.1 (fun eq => na (eq.symm ▸ z)),
       lt_of_le_of_ne i.2 (fun eq => nb (eq ▸ z))⟩,z⟩
    rw [e] at m
    exact m
  | succ n ih =>
    have ne : {x ∈ Ioo a b | f x=0}.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      exact mt (ncard_eq_zero fn).mpr (he.trans_ne (Nat.succ_ne_zero _))
    obtain ⟨t,i,minimal⟩ := fn.isCompact.exists_isLeast ne
    obtain ⟨x,k,y,l,z,d⟩ := cross i.1 i.2 (simple t i.1 i.2)
    have left := before c k.1.le (by
      intro u m q
      have r := lt_of_le_of_ne m.1 (fun eq => na (eq.symm ▸ q))
      have j := m.2.trans_lt k.2
      exact j.not_ge (minimal (show u ∈ {x ∈ Ioo a b | f x=0} from
        ⟨⟨r,j.trans i.1.2⟩,q⟩)))
    have e : {x ∈ Ioo y b | f x=0} = {x ∈ Ioo a b | f x=0} \ {t} := by
      ext u
      constructor
      · intro h
        have j := l.1.trans h.1.1
        exact ⟨⟨⟨i.1.1.trans j,h.1.2⟩,h.2⟩,j.ne'⟩
      intro h
      have j := lt_of_le_of_ne (minimal h.1) (Ne.symm h.2)
      exact ⟨⟨lt_of_not_ge (fun m => z u ⟨j,m⟩ h.1.2),h.1.1.2⟩,h.1.2⟩
    have right := ih l.2 (z y (right_mem_Ioc.mpr l.1)) (by rw [e]; exact fn.sdiff)
      (fun u m => simple u ⟨i.1.1.trans (l.1.trans m.1),m.2⟩) (by
        rw [e]
        exact Nat.add_right_cancel ((ncard_sdiff_singleton_add_one i fn).trans he))
    rw [left,d,Nat.even_add_one,← right]
    exact toggle _ _

end

theorem parity {u : Root} (h : nonlinear u) :
    (0<defect u ↔ 0<defect (swap u)) ↔ Odd (order u) := by
  have v₁ : Continuous (fun t : ℝ => (t,u)) := continuous_id.prodMk continuous_const
  have c := value_cont.comp v₁
  change Continuous (value u) at c
  have l := (start u).trans_ne (axes h).1
  have r := (finish u).trans_ne (axes h).2
  have m : (0<value u 0 ↔ 0<value u 1) ↔ Even (order u) :=
    crossing_parity c zero_lt_one l r (locations h).1
      (fun _ i z => nonzero_derivative h ⟨i,z⟩)
  have v : value u 0<0 ↔ ¬0<value u 0 :=
    ⟨fun j => j.not_gt,fun j => lt_of_le_of_ne (le_of_not_gt j) l⟩
  rw [start_defect,finish_defect,v,← Nat.not_even_iff_odd,← m]
  exact toggle _ _

#print axioms crossing_parity
#print axioms parity
end PC3461.Nodal
end
