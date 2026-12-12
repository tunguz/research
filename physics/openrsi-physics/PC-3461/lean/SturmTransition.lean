import SturmSpin

/- The exact sequence of transition values and the monotone spin
map on each half of the resonance graph. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {n m : ℕ} {t K : ℝ}

theorem mass_strict : StrictMono Sturm.mass := by
  intro i j l
  have e := (homogeneous i).ordered (homogeneous j) l
  linarith

theorem mass_limit : Tendsto Sturm.mass atTop (𝓝 (1/3)) := by
  apply tendsto_order.mpr
  constructor
  · intro a l
    obtain ⟨m,k⟩ := exists_nat_gt ((28*a-6)/(1-3*a))
    filter_upwards [eventually_ge_atTop m] with n i
    have y : (m:ℝ)≤n := by exact_mod_cast i
    have z : (n:ℝ)≤Sturm.degree n := by unfold Sturm.degree; nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
    have q := (div_lt_iff₀ (by linarith)).mp (k.trans_le (y.trans z))
    rw [Sturm.mass,lt_div_iff₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])]
    linarith
  exact fun _ h => Eventually.of_forall (fun n => (Sturm.mass_range n).2.trans h)

theorem levels : StrictMono Sturm.level ∧ (∀ n, 0<Sturm.level n ∧ Sturm.level n<32/729) ∧
    Tendsto Sturm.level atTop (𝓝 (32/729)) := by
  have a (i : ℕ) : Sturm.mass i ∈ Icc (0:ℝ) (1/3) :=
    ⟨(Sturm.mass_range i).1.le,(Sturm.mass_range i).2.le⟩
  have e : peak (1/3)=32/729 := by norm_num [peak]
  refine ⟨fun i j l => peak_mono (a i) (a j) (mass_strict l),fun i =>
    ⟨(Sturm.seed_data i).1,?_⟩,?_⟩
  · exact (peak_mono (a i) (by norm_num) (Sturm.mass_range i).2).trans_eq e
  rw [← e]
  exact ((show Continuous peak by unfold peak; fun_prop).tendsto _).comp mass_limit

theorem spinAt_zero (n : ℕ) : spinAt n 0=Sturm.level n := by
  rw [spinAt,(homogeneous n).graph]
  have v := congrArg (fun z : Triple => z.2.2) (seed_coords n).2
  exact (add_zero _).symm.trans v.symm

theorem spinAt_neg (i : t ∈ tilts n) : spinAt n (-t)=spinAt n t := by
  rw [spinAt,spinAt,even i,spin_neg]

theorem spinAt_abs (i : t ∈ tilts n) : spinAt n |t|=spinAt n t := by
  rcases le_total t 0 with l|l
  · rw [abs_of_nonpos l,spinAt_neg i]
  rw [abs_of_nonneg l]

theorem spinAt_pos (i : t ∈ tilts n) : 0<spinAt n t := by
  rw [spinAt,spin_eq]
  exact (in_graph i).1.kerr.pk

theorem on_half (i : t ∈ Ico 0 (cut n)) : t ∈ tilts n :=
  tilts_iff.mpr (by rw [abs_of_nonneg i.1]; exact i.2)

theorem spinAt_anti (n : ℕ) : StrictAntiOn (spinAt n) (Ico 0 (cut n)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun _ i => (spinAt_analytic (on_half i)).continuousAt.continuousWithinAt)
  rw [interior_Ico]
  exact fun _ i => spinAt_d i

theorem spinAt_max (i : t ∈ tilts n) :
    spinAt n t≤Sturm.level n ∧ (spinAt n t=Sturm.level n ↔ t=0) := by
  rcases eq_or_ne t 0 with rfl|e
  · simp [spinAt_zero]
  have y := spinAt_anti n (left_mem_Ico.mpr (cut_pos n))
    (show |t| ∈ Ico 0 (cut n) from ⟨abs_nonneg _,tilts_iff.mp i⟩) (abs_pos.mpr e)
  rw [spinAt_abs i,spinAt_zero] at y
  exact ⟨y.le,iff_of_false y.ne e⟩

theorem spin_edge (q : 0<t) : spin (edge t) t=0 := by
  have a : mid (edge t)=edge t*t := by
    unfold mid edge
    field_simp
    ring
  rw [spin_eq,Kerr.K,a]
  ring

theorem spinAt_limit (n : ℕ) : Tendsto (spinAt n) (𝓝[<] (cut n)) (𝓝 0) := by
  have c : Continuous (fun z : ℝ × ℝ => spin z.1 z.2) := by
    unfold spin Nodal.kerr nearP nearG mid
    fun_prop
  rw [← spin_edge (cut_pos n)]
  have a : Tendsto (fun x : ℝ => x) (𝓝[<] (cut n)) (𝓝 (cut n)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have b := (edge_limit (cut_upper n)).prodMk_nhds a
  have e := (c.tendsto (edge (cut n),cut n)).comp b
  exact e

theorem unique_tilt (p : 0<K) (q : K<Sturm.level n) :
    ∃! t, t ∈ Ioo 0 (cut n) ∧ spinAt n t=K := by
  obtain ⟨y,i,l⟩ := ((tilt_near n).and ((spinAt_limit n).eventually (gt_mem_nhds p))).exists
  have a := (le_abs_self y).trans_lt (tilts_iff.mp i.2)
  have b : Icc 0 y ⊆ Ico 0 (cut n) := fun _ j => ⟨j.1,j.2.trans_lt a⟩
  have c : ContinuousOn (spinAt n) (Icc 0 y) :=
    fun _ j => (spinAt_analytic (on_half (b j))).continuousAt.continuousWithinAt
  obtain ⟨t,j,k⟩ := intermediate_value_Ioo' i.1.le c (show K ∈ Ioo (spinAt n y) (spinAt n 0) from
    ⟨l,q.trans_eq (spinAt_zero n).symm⟩)
  have v : t ∈ Ioo 0 (cut n) := ⟨j.1,j.2.trans a⟩
  exact ⟨t,⟨v,k⟩,fun _ o => (spinAt_anti n).injOn (Ioo_subset_Ico_self o.1)
    (Ioo_subset_Ico_self v) (o.2.trans k.symm)⟩

#print axioms levels
#print axioms spinAt_anti
#print axioms unique_tilt
end PC3461.Bifurcation
end
