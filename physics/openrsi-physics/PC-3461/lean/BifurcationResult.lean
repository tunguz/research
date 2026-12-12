import SturmGap

/- Complete regular affine bifurcation locus in the normalized
shooting data topology. No spectral or continuation hypothesis
is assumed. The graph is single-valued, analytic on its open tilt
interval, even, and strictly increasing with absolute tilt. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {n : ℕ} {b t : ℝ} {u : Root}

theorem near_cut (n : ℕ) :
    ∀ᶠ y in 𝓝[<] (cut n), graph n y ∈ Icc (1/5:ℝ) 1 ∧ Resonance (graph n y) y n := by
  have p : 1/5<edge (cut n) := by
    rw [edge,lt_div_iff₀ (by linarith [cut_pos n])]
    linarith [cut_upper n]
  filter_upwards [tilt_near n,(edge_limit (cut_upper n)).eventually (lt_mem_nhds p)]
    with y i j
  have r := in_graph i.2
  exact ⟨⟨j.le,r.sharp.le.trans (by norm_num)⟩,r⟩

theorem shifted_limit (n : ℕ) :
    Tendsto (fun y => shift (graph n y)) (𝓝[<] (cut n)) (𝓝 (shift (edge (cut n)))) := by
  have p := edge_pos (cut_pos n).le
  have a : ContinuousAt shift (edge (cut n)) := by unfold shift; fun_prop (disch := positivity)
  exact a.tendsto.comp (edge_limit (cut_upper n))

theorem cut_strict : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro m
  refine (cut_mono (Nat.le_succ m)).lt_of_ne ?_
  intro e
  have h := shifted_limit (m+1)
  have a := near_cut (m+1)
  rw [← e] at h a
  obtain ⟨T,q⟩ := uniform_gap (sq_nonneg (cut m)) (by nlinarith [cut_pos m,cut_upper m])
  have l := (((shifted_limit m).sub h).pow 2).mul (tendsto_const_nhds (x:=T))
  have o := ge_of_tendsto l (show ∀ᶠ y in 𝓝[<] (cut m),
      1≤(shift (graph m y)-shift (graph (m+1) y))^2*T from by
    filter_upwards [near_cut m,a,tilt_near m] with y i j k
    have u := tilts_iff.mp k.2
    exact q m y _ _ (sq_le_sq.mpr (u.le.trans (le_abs_self _))) i.1 j.1 i.2 j.2)
  norm_num at o

theorem thresholds : StrictMono cut ∧ (∀ n, 1/4<cut n ∧ cut n<1) ∧
    Tendsto cut atTop (𝓝 1) ∧ ∀ n, Tendsto (graph n) (𝓝[<] (cut n)) (𝓝 (edge (cut n))) :=
  ⟨cut_strict,fun n => ⟨cut_lower n,cut_upper n⟩,cut_limit,fun n => edge_limit (cut_upper n)⟩

theorem curves (n : ℕ) :
    graph n 0=1-3*Sturm.mass n ∧
    AnalyticOnNhd ℝ (graph n) (Ioo (-(cut n)) (cut n)) ∧
    (∀ t, |t| < cut n → graph n (-t)=graph n t) ∧
    (∀ s t, |s| < |t| → |t| < cut n → graph n s<graph n t) ∧
    (∀ t, |t| < cut n → graph (n+1) t<graph n t) := by
  refine ⟨(homogeneous n).graph,fun _ i => (in_graph (tilts_iff.mpr (abs_lt.mpr i))).analytic.1,
    fun _ h => even (tilts_iff.mpr h),?_,?_⟩
  · intro s t l i
    exact (in_graph (tilts_iff.mpr (l.trans i))).strict (in_graph (tilts_iff.mpr i)) l
  intro t i
  have j := tilts_iff.mpr i
  exact (in_graph j).ordered (in_graph (nested (Nat.le_succ n) j)) (Nat.lt_succ_self n)

theorem resonance_location : Resonance b t n ↔ |t| < cut n ∧ b=graph n t := by
  constructor
  · intro r
    exact ⟨tilts_iff.mp ⟨_,r⟩,r.graph.symm⟩
  rintro ⟨i,rfl⟩
  exact in_graph (tilts_iff.mpr i)

theorem exact_location (k : ¬Nodal.nonlinear u) :
    Nodal.Resonant u n ↔ |(coords u.val).2.1| < cut n ∧
      (coords u.val).1=graph n (coords u.val).2.1 := by
  obtain ⟨h,e⟩ := kerr_coords k
  rw [← resonance_location]
  refine ⟨fun i => ⟨h,u,e,i⟩,?_⟩
  rintro ⟨_,v,j,r⟩
  have a : v=u := Subtype.ext (j.trans e.symm)
  exact a ▸ r

theorem affine_closure (k : ¬Nodal.nonlinear u) :
    u ∈ Nodal.regularClosure ↔
      ∃ n, |(coords u.val).2.1| < cut n ∧ (coords u.val).1=graph n (coords u.val).2.1 := by
  rw [(classification k).1]
  exact exists_congr (fun _ => exact_location k)

theorem bifurcation (k : ¬Nodal.nonlinear u) (n : ℕ) :
    (|(coords u.val).2.1| < cut n ∧ (coords u.val).1=graph n (coords u.val).2.1) ↔
      ∃ B, Branch u n (coords u.val).1 (coords u.val).2.1 B :=
  (exact_location k).symm.trans ((classification k).2 n)

#print axioms thresholds
#print axioms curves
#print axioms affine_closure
#print axioms bifurcation
end PC3461.Bifurcation
end
