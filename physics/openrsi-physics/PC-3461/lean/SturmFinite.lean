import SturmLog

/- No fixed nodal order reaches unit tilt. A sufficiently long but
finite logarithmic interval already forces more than n nodes. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b t d r x : ℝ} {n : ℕ} {V f j : ℝ → ℝ}

theorem Equation.many (v : Equation V f j) (k : (nodes f).Finite)
    (q : ∀ s ∈ Icc 0 (((n:ℝ)+1)*Real.pi), 1 < logV V s) :
    n<(nodes f).ncard := by
  have m (i : Fin (n+1)) : ∃ s ∈ Ioo (i.val*Real.pi) (i.val*Real.pi+Real.pi),
      f (logX s)=0 := by
    apply v.oscillate (by positivity)
    intro s a
    have l : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact q s ⟨(show 0 ≤ i.val*Real.pi by positivity).trans a.1.le,
      a.2.le.trans (by linarith [mul_le_mul_of_nonneg_right l Real.pi_pos.le])⟩
  choose s o e using m
  have a : StrictMono s := by
    intro i j l
    have h : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from l)
    exact (o i).2.trans_le ((show i.val*Real.pi+Real.pi≤j.val*Real.pi by
      linarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]).trans (o j).1.le)
  have sub : range (logX ∘ s) ⊆ nodes f := by
    rintro y ⟨i,rfl⟩
    exact ⟨logX_mem ((show 0 ≤ i.val*Real.pi by positivity).trans (o i).1.le),e i⟩
  have l := ncard_le_ncard sub k
  rw [ncard_range_of_injective (logX_strict.comp a).injective,Nat.card_eq_fintype_card,
    Fintype.card_fin] at l
  exact l

theorem large_potential (i : x ∈ Global.J) (k : 0≤r) (p : r<1)
    (q : 1-r≤(1-x^2)/4) (w : 6 ≤ shift b) :
    2<4*(1-x)^2*potential b r x := by
  have d := divisor_pos p i
  have a := sub_pos.mpr (interior_sq i)
  have y : 1-x^2≤1-r*x^2 := by nlinarith [sq_nonneg x]
  have o : 1-r*x^2≤2*(1-x^2) := by nlinarith [interior_sq i]
  have l : (1-x^2)^2≤divisor r x := by
    rw [sq,divisor]
    exact mul_le_mul_of_nonneg_left y a.le
  have v : divisor r x≤8*(1-x)^2 := by
    have s : 1-x^2≤2*(1-x) := by nlinarith [sq_nonneg (1-x)]
    have t' := pow_le_pow_left₀ a.le s 2
    unfold divisor
    linarith [mul_le_mul_of_nonneg_left o a.le]
  have c : 8*x^2*(1-r)^2≤divisor r x := by
    have m := pow_le_pow_left₀ (sub_pos.mpr p).le q 2
    nlinarith [mul_le_of_le_one_left (sq_nonneg (1-r)) (interior_sq i).le]
  have f' : 5/divisor r x≤potential b r x := by
    unfold potential plus minus
    field_simp [d.ne']
    linarith [mul_le_mul_of_nonneg_right (show 6 ≤ shift b*(1+r) by nlinarith) d.le]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left f' (by positivity))
  rw [← mul_div_assoc,lt_div_iff₀ d]
  linarith

theorem Choice.near_one (c : Choice t d) (i : x ∈ Global.J)
    (h : 1-(1-x^2)^2/128≤t) : 1-d^2 ≤ (1-x^2)/4 := by
  have a := sub_pos.mpr (interior_sq i)
  have e : (1-d^2)^2=(1-t)*(1+t)*(1+d^2)^2 := by
    rw [c.eq,incline]
    field_simp
    ring
  have k : t≤1 := by rw [c.eq,incline,div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1-d)]
  have y : (1-t)*(1+t)≤(1-x^2)^2/64 := by nlinarith
  have o : 0≤1+t := by nlinarith [interior_sq i,sq_nonneg x]
  have w : (1+d^2)^2≤4 := by nlinarith [c.sq,sq_nonneg d]
  have l := mul_le_mul y w (sq_nonneg _) (by positivity)
  nlinarith [c.sq]

theorem cut_upper (n : ℕ) : cut n<1 := by
  by_contra! p
  let a := ((n:ℝ)+1)*Real.pi
  have v : 0≤a := by unfold a; positivity
  have i := logX_mem v
  have k := interior_sq i
  let t := 1-(1-logX a^2)^2/128
  have m : 9/10<t := by unfold t; nlinarith [sq_nonneg (logX a)]
  have l : t ∈ tilts n := by
    rw [tilts_iff,abs_of_pos (by linarith : 0<t)]
    exact lt_of_lt_of_le (sub_lt_self _ (by positivity)) p
  obtain ⟨h,u,e,r⟩ := in_graph l
  have g := (Region.iff_edge.mp h).2.2
  rw [abs_of_pos (by linarith : 0<t),edge,lt_div_iff₀ (by linarith)] at g
  have w : 6 ≤ shift (graph n t) := by
    rw [shift,le_sub_iff_add_le,le_div_iff₀ (by linarith [h.pos])]
    nlinarith [h.pos]
  obtain ⟨d,c⟩ := choice h.small
  obtain ⟨f,j,y,count⟩ := symmetrize h e r c
  have many := y.toEquation.many (n:=n) y.fin (by
    intro s q
    have z : logX s≤logX a := logX_strict.monotone q.2
    have o := c.near_one i (show 1-(1-logX a^2)^2/128≤t from le_rfl)
    have f' : 1-d^2≤(1-logX s^2)/4 := by nlinarith [logX_pos q.1]
    have d' := large_potential (logX_mem q.1) (sq_nonneg d) c.sq f' w
    rw [logV]
    linarith)
  exact many.ne count.symm

#print axioms Equation.many
#print axioms cut_upper
end PC3461.Bifurcation
end
