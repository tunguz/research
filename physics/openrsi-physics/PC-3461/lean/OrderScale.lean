import OrderCeiling

/- Exact asymptotics of the homogeneous transition and of the
rational nodal obstruction. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open scoped ContDiff
open Bifurcation.AxisBounds Sturm

namespace Barrier
variable {u : Root} {W f g : ℝ → ℝ} {n : ℕ} {s x : ℝ}


def deficit (k : ℝ) := 1-k/(32/729)
def scaled (F : ℕ → ℝ) (n : ℕ) := (n:ℝ)^4*deficit (F n)

private theorem quadratic_scale {a b c d : ℝ} (p : 0<b) (q : 0≤c) (l : 0≤d) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(a/(b*(n:ℝ)^2+c*n+d))) atTop (𝓝 (a/b)) := by
  let G := fun x : ℝ => a/(b+c*x+d*x^2)
  have h : ContinuousAt G 0 := by unfold G; fun_prop (disch := simpa using p.ne')
  have e := h.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [show G 0=a/b by simp [G]] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n i
  have j : 0<(n:ℝ) := by exact_mod_cast i
  change G (1/n)=_
  unfold G
  field_simp

theorem level_scale : Tendsto (scaled Sturm.level) atTop (𝓝 (125/3)) := by
  let d := fun n => 1-3*Sturm.mass n
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2*d n) atTop (𝓝 (10/3)) := by
    apply (quadratic_scale (a:=10) (b:=3) (c:=21) (d:=28)
      (by norm_num) (by norm_num) (by norm_num)).congr
    intro m
    unfold d Sturm.mass Sturm.degree
    field_simp
    ring
  have z : Tendsto d atTop (𝓝 0) := by
    have e := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (Bifurcation.mass_limit.const_mul 3)
    norm_num at e
    exact e
  let P := fun x : ℝ => (15-7*x-9*x^2+3*x^3+2*x^4)/4
  have q : Tendsto (fun n : ℕ => ((n:ℝ)^2*d n)^2*P (d n)) atTop (𝓝 ((10/3)^2*P 0)) :=
    (h.pow 2).mul (((show Continuous P by unfold P; fun_prop).tendsto _).comp z)
  rw [show ((10:ℝ)/3)^2*P 0=125/3 by norm_num [P]] at q
  apply q.congr
  intro m
  unfold scaled deficit d P Sturm.level
  ring

theorem ceiling_scale : Tendsto (scaled ceiling) atTop (𝓝 (3/49)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2*distance n) atTop (𝓝 (1/7)) := by
    apply (quadratic_scale (a:=1) (b:=7) (c:=21) (d:=14)
      (by norm_num) (by norm_num) (by norm_num)).congr
    intro m
    unfold distance waveNumber
    ring
  have z : Tendsto distance atTop (𝓝 0) := by
    have v := h.mul ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2)
    rw [show ((1:ℝ)/7)*(0:ℝ)^2=0 by norm_num] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n i
    have j : 0<(n:ℝ) := by exact_mod_cast i
    field_simp
  let P := fun x : ℝ => (3+3*x^2+x^4)/(1+x^2)^3
  have q : Tendsto (fun n : ℕ => ((n:ℝ)^2*distance n)^2*P (distance n)) atTop
      (𝓝 ((1/7)^2*P 0)) :=
    (h.pow 2).mul (((show Continuous P by unfold P; fun_prop (disch := intro x; positivity)).tendsto _).comp z)
  rw [show ((1:ℝ)/7)^2*P 0=3/49 by norm_num [P]] at q
  apply q.congr
  intro m
  unfold scaled deficit P ceiling threshold
  field_simp
  ring

#print axioms level_scale
#print axioms ceiling_scale
end Barrier
end PC3461.Nodal
end
