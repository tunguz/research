import OrderDivision
import OrderEndpointSigns

/- The family G''/defect on moving intervals has local real analytic
extensions in all variables. Use the relative position in the interval
when projecting to Kerr, so the comparison also works at the far axis. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


def Divides (f : Root → ℝ → ℝ) (x : ℝ) (u : Root) :=
  ∃ H : Frame → ℝ, AnalyticAt ℝ H (x,u.val) ∧
    ∀ᶠ p : Sample in 𝓝 (x,u), p.1 ∈ segment p.2 → nonlinear p.2 →
      f p.2 p.1 / defect p.2=H (ambient p)

def scale (p : Sample) : Sample := (p.1*extent p.2,p.2)
def rescale (p : Sample) : Sample := (p.1/extent p.2,p.2)
def flatSample (z : Sample) : Sample := (z.1,retract z.2)

theorem scale_cont : Continuous scale := by
  have e := continuous_extent
  unfold scale; fun_prop

theorem rescale_cont : Continuous rescale :=
  (continuous_fst.div (continuous_extent.comp continuous_snd) (fun z => (pos z.2).ne')).prodMk
    continuous_snd

theorem unscale (p : Sample) : scale (rescale p)=p :=
  Prod.ext (div_mul_cancel₀ _ (pos p.2).ne') rfl

theorem unit {p : Sample} : (scale p).1 ∈ segment (scale p).2 ↔ p.1 ∈ Icc (0:ℝ) 1 := by
  have h := pos p.2
  simp only [scale,segment,mem_Icc,mul_nonneg_iff_of_pos_right h,mul_le_iff_le_one_left h]

variable {u : Root} {t x : ℝ}

private theorem scaled (h : ¬nonlinear u) (i : t ∈ Icc (0:ℝ) 1) :
    ∃ D : Frame → ℝ, AnalyticAt ℝ D (t,u.val) ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), p.1 ∈ Icc (0:ℝ) 1 → nonlinear p.2 →
        jet 2 p.2 (p.1*extent p.2)/defect p.2 = D (ambient p) := by
  obtain ⟨l,_,a,_,j⟩ := ends u
  let m : Frame → Frame := fun z => (z.1*l z.2,z.2)
  have d : AnalyticAt ℝ m (t,u.val) := by unfold m; fun_prop
  obtain ⟨H,b,f⟩ := jet_family _ ((unit (p:=(t,u))).mpr i) 2
  have k : m (t,u.val)=ambient (scale (t,u)) := by simp only [m,scale,ambient,j.self_of_nhds.1]
  have y : AnalyticAt ℝ H (m (t,u.val)) := k.symm ▸ b
  have q : ∀ᶠ p : Sample in 𝓝 (t,u), p.1 ∈ Icc (0:ℝ) 1 →
      jet 2 p.2 (p.1*extent p.2)=(H ∘ m) (ambient p) := by
    filter_upwards [(scale_cont.tendsto (t,u)).eventually f,
      (continuous_snd.tendsto (t,u)).eventually j] with p v l' w
    exact (v (unit.mpr w)).trans (by simp only [m,Function.comp_apply,scale,ambient,l'.1])
  obtain ⟨D,r,e⟩ := divide h (y.comp d)
  have z : Tendsto flatSample (𝓝 (t,u)) (𝓝 (t,u)) :=
    (continuous_fst.tendsto (t,u)).prodMk_nhds ((retract_at h).comp (continuous_snd.tendsto (t,u)))
  refine ⟨D,r,?_⟩
  filter_upwards [q,z.eventually q,(continuous_snd.tendsto (t,u)).eventually (retract_near h),
    (ambient_cont.tendsto (t,u)).eventually e] with p m₁ m₂ v j' w n
  have ew : ambient (flatSample p) = flat (ambient p) := Prod.ext rfl v.1
  have zero : (H ∘ m) (flat (ambient p))=0 := by
    rw [← ew,← m₂ w]
    exact zero_jet v.2 (unit.mpr (show (flatSample p).1 ∈ Icc (0:ℝ) 1 from w))
  rw [zero,sub_zero] at j'
  have nz : defect p.2≠0 := sub_ne_zero.mpr n
  rw [m₁ w,j',div_eq_iff nz,mul_comm]
  rfl

theorem divide_second (u : Root) (i : x ∈ segment u) : Divides (jet 2) x u := by
  by_cases h : nonlinear u
  · obtain ⟨H,b,f⟩ := jet_family _ i 2
    have d : AnalyticAt ℝ (fun z : Frame => z.2.2.2-kerr z.2.1 z.2.2.1) (x,u.val) := by
      unfold kerr; fun_prop
    exact ⟨_,b.div d (sub_ne_zero.mpr h),f.mono (fun _ m j _ => congrArg (· / _) (m j))⟩
  let t := x/extent u
  have j : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg i.1 (pos u).le,(div_le_one (pos u)).mpr i.2⟩
  obtain ⟨D,a,w⟩ := scaled h j
  obtain ⟨l,_,b,_,e⟩ := ends u
  let m : Frame → Frame := fun z => (z.1/l z.2,z.2)
  have v : l u.val≠0 := e.self_of_nhds.1.trans_ne (pos u).ne'
  have r : AnalyticAt ℝ m (x,u.val) := by unfold m; fun_prop (disch := exact v)
  have k : m (x,u.val)=(t,u.val) := by simp only [m,e.self_of_nhds.1,t]
  rw [← k] at a
  refine ⟨D ∘ m,a.comp r,?_⟩
  filter_upwards [(rescale_cont.tendsto (x,u)).eventually w,
    (continuous_snd.tendsto (x,u)).eventually e] with z wz ez i' h'
  have q := wz (unit.mp (by rw [unscale]; exact i')) h'
  simpa only [rescale,ambient,Function.comp_apply,m,ez.1,div_mul_cancel₀ _ (pos z.2).ne'] using q

#print axioms divide_second
end PC3461.Nodal
end
