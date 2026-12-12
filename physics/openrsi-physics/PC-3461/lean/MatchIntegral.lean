import MatchPath

/- Identification of the analytic implicit solution with every actual
regular flow germ through a nearby state. No uniform radius of germ
agreement is assumed. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {x : ℝ}

theorem d₁ (h : HasDerivAt f v x) : HasDerivAt (fun y => (f y).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt x h

theorem d₂ (h : HasDerivAt f v x) : HasDerivAt (fun y => (f y).2) v.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt x h

end

namespace Response
open AdSPaths
local notation "J" => Icc (0:ℝ) 1

variable {w : ℝ → S} {K x : ℝ} {a : Stage}

private theorem component (f g : ℝ → ℝ) (u v : AdSPaths.Path)
    (h : Tracks u f x) (d : Tracks v g x)
    (e : ∀ s ∈ J, HasDerivAt f (g (s*x)) (s*x)) :
    u - x • prim v = c (f 0) := by
  ext s
  change u s - x*(s.val*avg v s) = f 0
  rw [primitive h d e]
  ring

private theorem integrate (h : ∀ s : J, eval a s=w (s.val*x))
    (e : ∀ s ∈ J, Flow K w (s*x)) :
    a - x • integrated (rhs K a) = const (w 0) := by
  have p (s : J) : regular (eval a s) := (h s).symm ▸ (e _ s.property).1
  have b (s : J) : eval (rhs K a) s = vector K (w (s.val*x)) := by rw [rhs_eval p,h]
  let j := fun t => vector K (w t)
  have d (s : ℝ) (hs : s ∈ J) : HasDerivAt w (j (s*x)) (s*x) := (e s hs).2
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) (Prod.ext ?_ ?_)
  · exact component (fun t => (w t).1.1) (fun t => (j t).1.1) a.1.1 (rhs K a).1.1
      (fun s => congrArg (fun z => z.1.1) (h s)) (fun s => congrArg (fun z => z.1.1) (b s))
      (fun s hs => d₁ (d₁ (d s hs)))
  · exact component (fun t => (w t).1.2.1) (fun t => (j t).1.2.1) a.1.2.1 (rhs K a).1.2.1
      (fun s => congrArg (fun z => z.1.2.1) (h s)) (fun s => congrArg (fun z => z.1.2.1) (b s))
      (fun s hs => d₁ (d₂ (d₁ (d s hs))))
  · exact component (fun t => (w t).1.2.2.1) (fun t => (j t).1.2.2.1) a.1.2.2.1 (rhs K a).1.2.2.1
      (fun s => congrArg (fun z => z.1.2.2.1) (h s))
      (fun s => congrArg (fun z => z.1.2.2.1) (b s))
      (fun s hs => d₁ (d₂ (d₂ (d₁ (d s hs)))))
  · exact component (fun t => (w t).1.2.2.2) (fun t => (j t).1.2.2.2) a.1.2.2.2 (rhs K a).1.2.2.2
      (fun s => congrArg (fun z => z.1.2.2.2) (h s))
      (fun s => congrArg (fun z => z.1.2.2.2) (b s))
      (fun s hs => d₂ (d₂ (d₂ (d₁ (d s hs)))))
  · exact component (fun t => (w t).2.1) (fun t => (j t).2.1) a.2.1 (rhs K a).2.1
      (fun s => congrArg (fun z => z.2.1) (h s)) (fun s => congrArg (fun z => z.2.1) (b s))
      (fun s hs => d₁ (d₂ (d s hs)))
  exact component (fun t => (w t).2.2) (fun t => (j t).2.2) a.2.2 (rhs K a).2.2
    (fun s => congrArg (fun z => z.2.2) (h s)) (fun s => congrArg (fun z => z.2.2) (b s))
    (fun s hs => d₂ (d₂ (d s hs)))

theorem germ {y : Param} (h : regular y.2) :
    ∃ F : Input → S, AnalyticAt ℝ F (0,y) ∧
      ∀ᶠ z in 𝓝 y, ∀ w : ℝ → S, w 0=z.2 →
        (∀ᶠ t in 𝓝 (0:ℝ), Flow z.1 w t) → (fun t => F (t,z)) =ᶠ[𝓝 0] w := by
  obtain ⟨F,a,b⟩ := response h
  have l : Continuous (fun z : Param => ((0:ℝ),start z)) := by
    unfold start const flat
    fun_prop
  refine ⟨F,a,?_⟩
  filter_upwards [l.continuousAt.eventually (eventually_eventually_nhds.mpr b)] with z hz w e d
  obtain ⟨i,j⟩ := scale d
  rw [e] at j
  have r : Tendsto (fun t => (t,z.1,pack w t)) (𝓝 0) (𝓝 ((0:ℝ),start z)) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds j)
  filter_upwards [i,near d,r.eventually hz] with t ht dt jt
  have eq : (z.1,pack w t) - t • B (z.1,pack w t) = start z := by
    refine Prod.ext (show z.1-t*(0:ℝ)=z.1 by ring) ?_
    exact (integrate ht dt).trans (congrArg const e)
  exact (jt z eq).trans (by simpa using ht 1)

#print axioms germ
end Response
end PC3461.Match
end
