import AdSImplicit
import AdSPaths

/- The normalized path equation is an analytic equation on a real Banach
algebra. Its solution at s=1 gives all three profiles and the slope. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSResponse
open AdSPaths
local notation "I" => Icc (0:ℝ) 1
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
abbrev Box := AdSPaths.Path × AdSPaths.Path × AdSPaths.Path × AdSPaths.Path
abbrev Data := ℝ × ℝ × ℝ × ℝ

def c : ℝ →L[ℝ] AdSPaths.Path := ContinuousLinearMap.const ℝ _
def flat (y : Data) : Box := (c y.1,c y.2.1,c y.2.2.1,c y.2.2.2)
def time : AdSPaths.Path := ⟨Subtype.val,continuous_subtype_val⟩
def H (v : Box) : AdSPaths.Path := v.2.1 * Ring.inverse v.1 - c 2 + c 2 * v.1
def J (v : Box) : AdSPaths.Path := v.2.2.2 * Ring.inverse v.1 * (Ring.inverse v.2.1)^2 -
    v.2.1 * Ring.inverse v.1 + c 2 * v.1
def inc (v : Box) : Box :=
  (time * avg (v.1 * avg (H v) * Ring.inverse (avg v.2.2.1)),
   time * avg (v.2.1 * avg (J v) * Ring.inverse (avg v.2.2.1)),
   time * avg (c (-2) + c 6 * v.1),0)

def out (x : ℝ) (v : Box) : Data :=
  (v.1 1,v.2.1 1,v.2.2.1 1, x * avg v.2.2.1 1)

theorem inv_at {a : AdSPaths.Path} (h : IsUnit a) (s : I) :
    Ring.inverse a s = (a s)⁻¹ := by
  have m := DFunLike.congr_fun (Ring.mul_inverse_cancel a h) s
  exact eq_inv_of_mul_eq_one_right (show a s * Ring.inverse a s = 1 from m)

private theorem constant_unit {a : ℝ} (h : 0 < a) : IsUnit (c a) :=
  (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun _ => h.ne')

@[fun_prop] private theorem aa (a : AdSPaths.Path) : AnalyticAt ℝ (fun x => avg x) a :=
  avg.analyticAt a
@[fun_prop] private theorem ac (a : ℝ) : AnalyticAt ℝ (fun x => c x) a :=
  c.analyticAt a
def last : AdSPaths.Path →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (1 : I)
@[fun_prop] private theorem al (a : AdSPaths.Path) : AnalyticAt ℝ (fun x => last x) a :=
  last.analyticAt a

theorem analytic {g p κ : ℝ} (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    AnalyticAt ℝ inc (flat (g,p,κ,K)) := by
  let a := flat (g,p,κ,K)
  have ag : AnalyticAt ℝ (fun v : Box => Ring.inverse v.1) a :=
    (analyticOnNhd_inverse (𝕜 := ℝ) _ (show IsUnit a.1 from constant_unit hg)).comp analyticAt_fst
  have ap : AnalyticAt ℝ (fun v : Box => Ring.inverse v.2.1) a :=
    (analyticOnNhd_inverse (𝕜 := ℝ) _ (show IsUnit a.2.1 from constant_unit hp)).comp (f := fun v : Box => v.2.1) (by fun_prop)
  have nu : IsUnit (avg a.2.2.1) := by
    change IsUnit (avg (ContinuousMap.const _ κ))
    rw [avg_const]
    exact constant_unit hk
  have ar : AnalyticAt ℝ (fun v : Box => Ring.inverse (avg v.2.2.1)) a :=
    (analyticOnNhd_inverse (𝕜 := ℝ) _ nu).comp (f := fun v : Box => avg v.2.2.1) (by fun_prop)
  have ah : AnalyticAt ℝ H a := by unfold H; fun_prop
  have aj : AnalyticAt ℝ J a := by unfold J; fun_prop
  change AnalyticAt ℝ inc a
  unfold inc
  fun_prop

private theorem output (p : ℝ × Box) :
    AnalyticAt ℝ (fun z : ℝ × Box => out z.1 z.2) p := by
  change AnalyticAt ℝ (fun z : ℝ × Box =>
    (last z.2.1,last z.2.2.1,last z.2.2.2.1,z.1 * last (avg z.2.2.2.1))) p
  fun_prop

/-- A single analytic map in all four data and the terminal coordinate.
The characterization holds on an open neighborhood in the product of
the time line and the space of paths. -/
theorem response {g p κ : ℝ} (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    ∃ F : ℝ × Data → Data, AnalyticAt ℝ F (0,g,p,κ,K) ∧
      ∀ᶠ z : ℝ × Box in 𝓝 (0,flat (g,p,κ,K)), ∀ y : Data,
        z.2 - z.1 • inc z.2 = flat y → F (z.1,y) = out z.1 z.2 := by
  obtain ⟨r,ar,eq⟩ := AdSImplicit.solve (analytic hg hp hk K)
  let u := fun z : ℝ × Data => r (z.1,flat z.2)
  have au : AnalyticAt ℝ u (0,g,p,κ,K) :=
    ar.comp (f := fun z : ℝ × Data => (z.1,flat z.2)) (by unfold flat; fun_prop)
  refine ⟨fun z => out z.1 (u z), (output _).comp (analyticAt_fst.prod au), ?_⟩
  filter_upwards [eq] with z ez y ey
  simp only [u,← ey,ez]

#print axioms inv_at
#print axioms analytic
#print axioms response
end PC3461.AdSResponse
end
