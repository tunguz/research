import MatchState

/- An analytic implicit inverse on paths, for the ordinary nonsingular
part of the flow. Time and the initial state vary simultaneously. -/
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
abbrev Stage := Box × AdSPaths.Path × AdSPaths.Path
abbrev Product := ℝ × Stage
abbrev Input := ℝ × Param

def const (y : S) : Stage := (flat y.1,c y.2.1,c y.2.2)

def start (y : Param) : Product := (y.1,const y.2)

def rhs (K : ℝ) (w : Stage) : Stage :=
  let ((g,p,r,q),u,v) := w
  ((g*u*Ring.inverse q,p*v*Ring.inverse q,c (-2)+c 6*g,r),
    p*Ring.inverse g - c 2 + c 2*g,
    c K*Ring.inverse g*(Ring.inverse p)^2 - p*Ring.inverse g + c 2*g)

def prim (p : AdSPaths.Path) := time * avg p

def integrated (w : Stage) : Stage :=
  ((prim w.1.1,prim w.1.2.1,prim w.1.2.2.1,prim w.1.2.2.2),prim w.2.1,prim w.2.2)

def B (z : Product) : Product := (0,integrated (rhs z.1 z.2))

def eval (w : Stage) (s : Icc (0:ℝ) 1) : S :=
  ((w.1.1 s,w.1.2.1 s,w.1.2.2.1 s,w.1.2.2.2 s),w.2.1 s,w.2.2 s)

private theorem unit {a : ℝ} (h : 0 < a) : IsUnit (c a) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun _ => h.ne')

@[fun_prop] private theorem aa (a : AdSPaths.Path) : AnalyticAt ℝ (fun x => avg x) a :=
  avg.analyticAt a
@[fun_prop] private theorem ac (a : ℝ) : AnalyticAt ℝ (fun x => c x) a :=
  c.analyticAt a
@[fun_prop] private theorem al (a : AdSPaths.Path) : AnalyticAt ℝ (fun x => last x) a :=
  last.analyticAt a

private theorem analytic {y : Param} (h : regular y.2) : AnalyticAt ℝ B (start y) := by
  let a := start y
  have ag : AnalyticAt ℝ (fun v : Product => Ring.inverse v.2.1.1) a :=
    (analyticOnNhd_inverse (𝕜 := ℝ) _ (show IsUnit a.2.1.1 from unit h.1)).comp
      (f := fun v : Product => v.2.1.1) (by fun_prop)
  have ap : AnalyticAt ℝ (fun v : Product => Ring.inverse v.2.1.2.1) a :=
    (analyticOnNhd_inverse (𝕜 := ℝ) _ (show IsUnit a.2.1.2.1 from unit h.2.1)).comp
      (f := fun v : Product => v.2.1.2.1) (by fun_prop)
  have aq : AnalyticAt ℝ (fun v : Product => Ring.inverse v.2.1.2.2.2) a :=
    (analyticOnNhd_inverse (𝕜 := ℝ) _ (show IsUnit a.2.1.2.2.2 from unit h.2.2)).comp
      (f := fun v : Product => v.2.1.2.2.2) (by fun_prop)
  have ar : AnalyticAt ℝ (fun v : Product => rhs v.1 v.2) a := by
    unfold rhs
    fun_prop
  have ai : AnalyticAt ℝ integrated (rhs a.1 a.2) := by
    unfold integrated prim
    fun_prop
  exact analyticAt_const.prod (ai.comp (f:=fun v : Product => rhs v.1 v.2) ar)

private theorem output (z : Product) : AnalyticAt ℝ (fun u : Product => eval u.2 1) z := by
  change AnalyticAt ℝ (fun u : Product => ((last u.2.1.1,last u.2.1.2.1,
    last u.2.1.2.2.1,last u.2.1.2.2.2),last u.2.2.1,last u.2.2.2)) z
  fun_prop

theorem response {y : Param} (h : regular y.2) :
    ∃ F : Input → S, AnalyticAt ℝ F (0,y) ∧
      ∀ᶠ z : ℝ × Product in 𝓝 (0,start y), ∀ x : Param,
        z.2 - z.1 • B z.2 = start x → F (z.1,x) = eval z.2.2 1 := by
  obtain ⟨r,ar,eq⟩ := AdSImplicit.solve (analytic h)
  let u := fun z : Input => r (z.1,start z.2)
  have au : AnalyticAt ℝ u (0,y) :=
    ar.comp (f := fun z : Input => (z.1,start z.2)) (by unfold start const flat; fun_prop)
  refine ⟨fun z => eval (u z).2 1, (output _).comp au, ?_⟩
  filter_upwards [eq] with z ez x ex
  simp only [u,← ex,ez]

#print axioms response
end Response
end PC3461.Match
end
