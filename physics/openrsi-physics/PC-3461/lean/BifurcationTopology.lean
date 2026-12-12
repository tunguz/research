import BifurcationObserve

/- The topology of shooting data is exactly the topology of uniform
convergence of G on the fixed interval. In particular, all higher G
jets converge uniformly in that topology. This holds globally, on
both the affine and non-affine parts of the solution set. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal

namespace AxisBounds
variable (u : Root) {x : ℝ}

theorem observed_next (n : ℕ) {C : ℝ} (p : 0<C)
    (h : ∀ v : Root, ∀ y ∈ Ioo 0 radius, |jet (n+2) v y|≤C)
    (c : ∀ a ∈ Ico 0 radius, Tendsto (fun v => jet n v a) (observed u) (𝓝 (jet n u a)))
    (i : x ∈ Ico 0 radius) :
    Tendsto (fun v => jet (n+1) v x) (observed u) (𝓝 (jet (n+1) u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε y
  obtain ⟨b,l,m⟩ := exists_between (lt_min (sub_pos.mpr i.2)
    (div_pos y (show 0<3*C by positivity)))
  obtain ⟨k,q⟩ := lt_min_iff.mp m
  rw [lt_div_iff₀ (by positivity)] at q
  have j : x+b ∈ Ico 0 radius := ⟨add_nonneg i.1 l.le,by linarith⟩
  let S := fun v => (jet n v (x+b)-jet n v x)/b
  have d : Tendsto S (observed u) (𝓝 (S u)) := ((c _ j).sub (c _ i)).div_const b
  have v (w : Root) : dist (jet (n+1) w x) (S w)≤C*b :=
    (Real.dist_eq _ _).trans_le (approximate w n p.le (h w) i.1 l j.2.le)
  filter_upwards [Metric.tendsto_nhds.mp d (ε/3) (by positivity)] with w s
  apply lt_of_le_of_lt (dist_triangle (jet (n+1) w x) (S w) (jet (n+1) u x))
  linarith [v w,v u,dist_triangle (S w) (S u) (jet (n+1) u x),dist_comm (S u) (jet (n+1) u x)]

theorem observed_one (i : x ∈ Ico 0 radius) :
    Tendsto (fun v => jet 1 v x) (observed u) (𝓝 (jet 1 u x)) := by
  apply observed_next u 0 (by norm_num : (0:ℝ)<33554432) (fun v _ y => (universal v y).1) _ i
  intro a j
  simpa only [jet,iteratedDerivWithin_zero] using! observed_warp u (Ico_subset_Icc_self j)

theorem observed_two :
    Tendsto (fun v => jet 2 v 0) (observed u) (𝓝 (jet 2 u 0)) :=
  observed_next u 1 (by norm_num : (0:ℝ)<10737418240) (fun v _ y => (universal v y).2)
    (fun _ i => observed_one u i) (left_mem_Ico.mpr radius_pos)

def inspectAxis (v : Root) : Triple := (Nodal.warp v 0,jet 1 v 0,jet 2 v 0)
def recover (z : Triple) : Triple :=
  let g := z.1
  let p := z.2.1+2*g*(1-g)
  (g,p,(z.2.2+2*(1-g)*(p-g))*(2*g*p))

theorem recover_val : recover (inspectAxis u)=u.val := by
  have j : Nodal.warp u 0=u.val.1 := (prof u).first
  have f : jet 1 u 0=u.val.2.1-2*u.val.1*(1-u.val.1) := by
    have v := NegativeJet.first (prof u).sys (prof u).slope
    rw [(prof u).first,(prof u).second] at v
    simpa only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using! v
  have g : jet 2 u 0=u.val.2.2/(2*u.val.1*u.val.2.1)-2*(1-u.val.1)*(u.val.2.1-u.val.1) := by
    have v := NegativeJet.second (prof u).sys (prof u).slope
    rw [(prof u).first,(prof u).second] at v
    simpa only [jet,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using! v
  have p := (Negative.range u.property).1
  have q := (Negative.range u.property).2.2.1
  simp only [recover,inspectAxis,j,f,g,sub_add_cancel,div_mul_cancel₀ _
    (show 2*u.val.1*u.val.2.1≠0 by positivity)]

theorem observed_le : observed u ≤ 𝓝 u := by
  have s := observed_one u (left_mem_Ico.mpr radius_pos)
  have o : Tendsto inspectAxis (observed u) (𝓝 (inspectAxis u)) :=
    (observed_warp u (left_mem_Icc.mpr radius_pos.le)).prodMk_nhds (s.prodMk_nhds (observed_two u))
  have l : Continuous recover := by unfold recover; fun_prop
  have k := (l.tendsto _).comp o
  simp only [Function.comp_def,recover_val] at k
  exact tendsto_id'.mp (tendsto_subtype_rng.mpr k)

end AxisBounds

theorem profile_embedding : Topology.IsEmbedding profile :=
  (Topology.isInducing_iff_nhds.mpr fun u => le_antisymm
    (profile_cont.tendsto u).le_comap (AxisBounds.observed_le u)).isEmbedding

theorem convergence {α : Type*} {s : Filter α} {v : α → Root} {u : Root} :
    Tendsto (fun y => profile (v y)) s (𝓝 (profile u)) ↔ Tendsto v s (𝓝 u) :=
  profile_embedding.tendsto_nhds_iff.symm

theorem uniform_jets {α : Type*} {s : Filter α} {v : α → Root} {u : Root}
    (h : Tendsto (fun y => profile (v y)) s (𝓝 (profile u))) (n : ℕ) :
    Tendsto (fun y => derivative (v y) n) s (𝓝 (derivative u n)) :=
  ((derivative_cont n).tendsto _).comp (convergence.mp h)

#print axioms profile_embedding
#print axioms convergence
#print axioms uniform_jets
end PC3461.Bifurcation
end
