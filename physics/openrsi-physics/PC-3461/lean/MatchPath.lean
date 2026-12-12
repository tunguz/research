import MatchResponse

/- Scale an arbitrary actual local trajectory to the unit interval.
Only C¹ regularity is needed here. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

namespace Response
open AdSPaths
local notation "J" => Icc (0:ℝ) 1

def pack (w : ℝ → S) (x : ℝ) : Stage :=
  ((path (fun t => (w t).1.1) x,path (fun t => (w t).1.2.1) x,
    path (fun t => (w t).1.2.2.1) x,path (fun t => (w t).1.2.2.2) x),
    path (fun t => (w t).2.1) x,path (fun t => (w t).2.2) x)

private theorem trace {f : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt f t) :
    (∀ᶠ x in 𝓝 (0:ℝ), Tracks (path f x) f x) ∧
    Tendsto (path f) (𝓝 0) (𝓝 (c (f 0))) := by
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), Tracks (path f x) f x := by
    filter_upwards [near h] with x hx
    have a : Continuous (fun s : J => f (s.val*x)) := by
      rw [continuous_iff_continuousAt]
      exact fun s => (hx _ s.property).comp (f := fun t : J => t.val*x) (by fun_prop)
    intro s
    simp [path,a]
  refine ⟨ht,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have small : ∀ᶠ x in 𝓝 (0:ℝ), dist (f x) (f 0) < ε/2 :=
    h.self_of_nhds.tendsto (ball_mem_nhds _ (half_pos he))
  filter_upwards [ht, near small] with x hx hs
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [ContinuousMap.norm_le _ (half_pos he).le]
  intro s
  change ‖path f x s - f 0‖ ≤ ε/2
  rw [hx s, ← dist_eq_norm_sub]
  exact (hs _ s.property).le

variable {w : ℝ → S} {K : ℝ}

theorem scale (h : ∀ᶠ t in 𝓝 (0:ℝ), Flow K w t) :
    (∀ᶠ x in 𝓝 (0:ℝ), ∀ s : J, eval (pack w x) s = w (s.val*x)) ∧
      Tendsto (pack w) (𝓝 0) (𝓝 (const (w 0))) := by
  have hm := h.mono fun _ d => d.2.continuousAt
  have g := trace (f:=fun t => (w t).1.1) (hm.mono fun _ d => d.fst.fst)
  have p := trace (f:=fun t => (w t).1.2.1) (hm.mono fun _ d => d.fst.snd.fst)
  have r := trace (f:=fun t => (w t).1.2.2.1) (hm.mono fun _ d => d.fst.snd.snd.fst)
  have q := trace (f:=fun t => (w t).1.2.2.2) (hm.mono fun _ d => d.fst.snd.snd.snd)
  have u := trace (f:=fun t => (w t).2.1) (hm.mono fun _ d => d.snd.fst)
  have v := trace (f:=fun t => (w t).2.2) (hm.mono fun _ d => d.snd.snd)
  refine ⟨?_,(g.2.prodMk_nhds (p.2.prodMk_nhds (r.2.prodMk_nhds q.2))).prodMk_nhds
    (u.2.prodMk_nhds v.2)⟩
  filter_upwards [g.1,p.1,r.1,q.1,u.1,v.1] with x g p r q u v s
  exact Prod.ext (Prod.ext (g s) (Prod.ext (p s) (Prod.ext (r s) (q s))))
    (Prod.ext (u s) (v s))

theorem rhs_eval {a : Stage} (h : ∀ s : J, regular (eval a s)) (K : ℝ) (s : J) :
    eval (rhs K a) s = vector K (eval a s) := by
  have g : IsUnit a.1.1 :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun t => (h t).1.ne')
  have p : IsUnit a.1.2.1 :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun t => (h t).2.1.ne')
  have q : IsUnit a.1.2.2.2 :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun t => (h t).2.2.ne')
  simp only [eval,rhs,vector,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,ContinuousMap.pow_apply,inv_at g,inv_at p,inv_at q,div_eq_mul_inv,
    mul_inv,inv_pow,mul_assoc]
  rfl

#print axioms scale
#print axioms rhs_eval
end Response
end PC3461.Match
end
