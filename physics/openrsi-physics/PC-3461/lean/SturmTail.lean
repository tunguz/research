import SturmLayer

/- At fixed K, the positive ordered attachments move strictly
towards the singular extreme tilt as the order increases. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {n m : ℕ} {K b t : ℝ}

theorem graph_vanish (v : |t|<1) : Tendsto (fun n => graph n t) atTop (𝓝 0) := by
  have i : ∀ᶠ n : ℕ in atTop, t ∈ tilts n :=
    (cut_limit.eventually (lt_mem_nhds v)).mono fun _ h => tilts_iff.mpr h
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => i.mono (fun _ j => h.trans (in_graph j).1.pos)
  intro x l
  obtain ⟨d,a⟩ := choice v
  obtain ⟨y,w⟩ := exists_nat_gt ((shift x*(1+d^2)+16*d^2)/(1-d^2))
  filter_upwards [i,eventually_ge_atTop y] with n k r
  have g : (y:ℝ)≤n := by exact_mod_cast r
  have z : (n:ℝ) ≤ Sturm.degree n+4 := by unfold Sturm.degree; nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have s := (div_lt_iff₀ (sub_pos.mpr a.sq)).mp (w.trans_le (g.trans z))
  by_contra! e
  have f : shift (graph n t) ≤ shift x := by
    unfold shift
    exact sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left e (by norm_num))) le_rfl
  linarith [(in_graph k).upper a,mul_le_mul_of_nonneg_right f (show 0≤1+d^2 by positivity)]

theorem spinAt_tail (v : |t|<1) : Tendsto (fun n => spinAt n t) atTop (𝓝 (32/729)) := by
  have c : Continuous (fun x => spin x t) := by unfold spin Nodal.kerr nearP nearG mid; fun_prop
  have a : spin 0 t=32/729 := by unfold spin Nodal.kerr nearP nearG mid; ring
  rw [← a]
  exact (c.tendsto 0).comp (graph_vanish v)

def tau (K : ℝ) (n : ℕ) := if i : 0<K ∧ K<Sturm.level n then
    (unique_tilt i.1 i.2).exists.choose else 0

theorem tau_mem (p : 0<K) (q : K<Sturm.level n) :
    tau K n ∈ Ioo 0 (cut n) ∧ spinAt n (tau K n)=K := by
  rw [tau,dite_eq_left (show 0<K ∧ K<Sturm.level n from ⟨p,q⟩)]
  exact (unique_tilt p q).exists.choose_spec

theorem tau_strict (p : 0<K) (q : K<Sturm.level n) (l : n < m) : tau K n<tau K m := by
  obtain ⟨i,h⟩ := tau_mem p q
  obtain ⟨j,k⟩ := tau_mem p (q.trans (levels.1 l))
  have r := on_half (Ioo_subset_Ico_self i)
  have a := in_graph r
  have b' := in_graph (nested l.le r)
  have d := spin_decreasing a.1.small
    ⟨b'.1.pos,(Region.iff_edge.mp b'.1).2.2⟩ ⟨a.1.pos,(Region.iff_edge.mp a.1).2.2⟩ (a.ordered b' l)
  have y : spinAt m (tau K m)<spinAt m (tau K n) := (k.trans h.symm).trans_lt d
  by_contra! e
  exact y.not_ge ((spinAt_anti m).antitoneOn (Ioo_subset_Ico_self j)
    ⟨i.1.le,i.2.trans (cut_strict l)⟩ e)

theorem tau_limit (p : 0<K) (q : K<32/729) : Tendsto (tau K) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x h
    obtain ⟨y,o,v⟩ := exists_between (max_lt h zero_lt_one)
    have a := (le_max_left _ _).trans_lt o
    have b' := (le_max_right _ _).trans_lt o
    have l : |y|<1 := by rw [abs_of_pos b']; exact v
    filter_upwards [levels.2.2.eventually (lt_mem_nhds q),cut_limit.eventually (lt_mem_nhds v),
      (spinAt_tail l).eventually (lt_mem_nhds q)] with n r j k
    obtain ⟨i,d⟩ := tau_mem p r
    refine a.trans ?_
    by_contra! e
    exact (show K<spinAt n y from k).not_ge
      (((spinAt_anti n).antitoneOn (Ioo_subset_Ico_self i) ⟨b'.le,j⟩ e).trans_eq d)
  intro x h
  filter_upwards [levels.2.2.eventually (lt_mem_nhds q)] with n r
  exact ((tau_mem p r).1.2.trans (cut_upper n)).trans h

#print axioms graph_vanish
#print axioms tau_strict
#print axioms tau_limit
end PC3461.Bifurcation
end
