import SturmThreshold

/- Comparison to the exact homogeneous mode of the same order. The
singular terms of order two cancel, leaving an explicit upper bound
for n(n+7) on compact tilt ranges where b is bounded below. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b c d t r x : ℝ} {n : ℕ}

theorem Choice.abs_le (v : Choice t d) : |d| ≤ |t| := by
  rw [v.eq,incline,abs_div,abs_mul,abs_of_pos (by positivity : 0<1+d^2),
    abs_of_pos (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (abs_nonneg d) (sub_pos.mpr v.sq).le]

theorem Choice.sq_le (v : Choice t d) : d^2≤t^2 :=
  sq_le_sq.mpr v.abs_le

theorem at_zero (n : ℕ) : shift (1-3*Sturm.mass n)=Sturm.degree n+4 := by
  have q := (homogeneous n).1.pos
  unfold shift
  rw [sub_eq_iff_eq_add,div_eq_iff (mul_pos (by norm_num) q).ne']
  have p : 0≤Sturm.degree n := by unfold Sturm.degree; positivity
  unfold Sturm.mass
  field_simp
  ring

theorem less_than_seed (k : 0≤r) (p : r<1) (q : 0<shift c)
    (l : shift b*(1+r)+16*r < shift c*(1-r)) (i : x ∈ Global.J) :
    potential b r x < potential c 0 x := by
  have a := sub_pos.mpr (interior_sq i)
  have m : 1-r≤1-r*x^2 := by nlinarith [interior_sq i]
  have o := (sub_pos.mpr p).trans_le m
  have g : 8*x^2*r*((1-r*x^2)+(1-r))≤16*r*(1-r*x^2) := by
    have d' := mul_le_mul_of_nonneg_left (add_le_add_right m (1-r*x^2)) (show 0≤8*x^2*r by positivity)
    have y := mul_le_of_le_one_left (mul_nonneg k o.le) (interior_sq i).le
    linarith
  have y := mul_le_mul_of_nonneg_left m q.le
  have z := mul_lt_mul_of_pos_right (l.trans_le y) o
  simp only [potential,plus,minus,divisor,zero_mul,sub_zero,mul_one,add_zero]
  field_simp [a.ne',o.ne']
  linarith [mul_pos a (sub_pos.mpr z),mul_nonneg a.le (sub_nonneg.mpr g)]

theorem Resonance.upper (v : Resonance b t n) (h : Choice t d) :
    (Sturm.degree n+4)*(1-d^2) ≤ shift b*(1+d^2)+16*d^2 := by
  by_contra! p
  obtain ⟨a,w,e,z⟩ := v
  obtain ⟨f,j,u,l⟩ := symmetrize a e z h
  have o : Choice 0 0 := ⟨by norm_num,by norm_num [incline]⟩
  obtain ⟨g,k,c,y⟩ := symmetrize (seed_coords n).1 (seed_coords n).2 (Sturm.homogeneous n) o
  rw [zero_pow (by norm_num : 2≠0)] at c
  rw [← at_zero] at p
  have s : 0<shift (1-3*Sturm.mass n) := by rw [at_zero]; unfold Sturm.degree; positivity
  exact (u.compare c.toEquation (fun _ i => less_than_seed (sq_nonneg d) h.sq s p i) c.fin).ne
    (l.trans y.symm)

theorem Resonance.small (v : Resonance b t n) (a : |t| ≤ 1/4) : b<5/9 := by
  by_contra! e
  obtain ⟨d,h⟩ := choice v.1.small
  have z : d^2≤1/16 := by
    obtain ⟨o,q⟩ := abs_le.mp (h.abs_le.trans a)
    nlinarith
  have r : shift b≤2/3 := by
    rw [shift,sub_le_iff_le_add,div_le_iff₀ (by linarith)]
    linarith
  have p : 0≤Sturm.degree n := by unfold Sturm.degree; positivity
  linarith [v.upper h,mul_le_mul_of_nonneg_right r (show 0≤1+d^2 by positivity),
    mul_nonneg p (sub_pos.mpr h.sq).le]

theorem cut_lower (n : ℕ) : 1/4<cut n := by
  by_contra! q
  have e : 5/9<edge (cut n) := by
    rw [edge,lt_div_iff₀ (by linarith [cut_pos n])]
    linarith
  obtain ⟨t,i,h⟩ := edge_reached (q.trans_lt (by norm_num)) e
  exact h.not_ge ((in_graph i).small ((tilts_iff.mp i).le.trans q)).le

theorem threshold_estimate (n : ℕ) : (Sturm.degree n+4)*(1-cut n^2)≤48 := by
  rcases (cut_le n).eq_or_lt with e|l
  · rw [e]
    norm_num
  have s : 1/5<edge (cut n) := by
    rw [edge,lt_div_iff₀ (by linarith [cut_pos n])]
    linarith
  obtain ⟨t,i,h⟩ := edge_reached l s
  obtain ⟨d,j⟩ := choice (in_graph i).1.small
  have k : d^2≤cut n^2 := sq_le_sq.mpr ((j.abs_le.trans (tilts_iff.mp i).le).trans (le_abs_self _))
  have r : shift (graph n t)≤16 := by
    rw [shift,sub_le_iff_le_add,div_le_iff₀ (by linarith)]
    linarith
  have p : 0≤Sturm.degree n+4 := by unfold Sturm.degree; positivity
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left k 1) p).trans (((in_graph i).upper j).trans ?_)
  linarith [mul_le_mul_of_nonneg_right r (show 0≤1+d^2 by positivity),j.sq]

theorem cut_limit : Tendsto cut atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x h
    obtain ⟨m,v⟩ := exists_nat_gt (48/(1-x))
    filter_upwards [eventually_ge_atTop m] with n k
    have p : 0≤Sturm.degree n := by unfold Sturm.degree; positivity
    have y : (m:ℝ)≤n := by exact_mod_cast k
    have j : (n:ℝ) ≤ Sturm.degree n+4 := by unfold Sturm.degree; nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
    have s := (div_lt_iff₀ (sub_pos.mpr h)).mp (v.trans_le (y.trans j))
    by_contra! a
    have l : cut n^2≤x := by nlinarith [cut_le n,cut_pos n]
    linarith [threshold_estimate n,mul_nonneg (show 0≤Sturm.degree n+4 by linarith)
      (sub_nonneg.mpr l)]
  exact fun _ h => Eventually.of_forall (fun n => (cut_le n).trans_lt h)

#print axioms Resonance.upper
#print axioms cut_lower
#print axioms threshold_estimate
#print axioms cut_limit
end PC3461.Bifurcation
end
