import BifurcationRegular

/- A regular mode imposes the same matching condition as the two
canonical launches. All regular modes have the same nodal set. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b t x : ℝ} {u : Root} {m n : ℕ} {f j g k : ℝ → ℝ}

theorem cross_end (r : Regular b t f j) (s : Pair b t g k)
    {U : Set ℝ} {e : ℝ} (c : ContinuousOn g U) (d : ContinuousOn k U)
    (a : Global.J ⊆ U) (o : U ⊆ Global.I) (l : e ∈ U) (p : j e=0) (q : k e=0)
    (i : x ∈ Global.J) : cross f j g k x=0 := by
  have b' : EqOn (cross f j g k) (fun _ => cross f j g k x) Global.J :=
    fun _ v => cross_same r.toPair s v i
  have h : ContinuousOn (cross f j g k) U :=
    ((r.c.mono o).mul d).sub ((r.d.mono o).mul c)
  have n' : U ⊆ closure Global.J := by
    unfold Global.J
    rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)]
    exact o
  have w := b'.of_subset_closure h continuousOn_const a n' l
  exact w.symm.trans (by simp [cross,p,q])

theorem Regular.left_wave (h : Region b t) (r : Regular b t f j)
    (i : x ∈ Global.J) :
    cross f j (wave b t 1) (current b t 1) x=0 :=
  cross_end r (h.pair zero_lt_one) (h.half_wave zero_lt_one) (h.half_current zero_lt_one)
    Ioo_subset_Ico_self Ico_subset_Icc_self (by norm_num) r.left (current_start _ _ _) i

theorem Regular.right_wave (h : Region b t) (r : Regular b t f j)
    (i : x ∈ Global.J) :
    cross f j (reflect (wave b (-t) (otherSlope t))) (opposite (current b (-t) (otherSlope t))) x=0 := by
  have o : MapsTo (fun y => -y) (Ioc (-1:ℝ) 1) (Ico (-1:ℝ) 1) := by
    intro y w
    constructor <;> linarith [w.1,w.2]
  have a : ContinuousOn (fun y => -y) (Ioc (-1:ℝ) 1) := by fun_prop
  exact cross_end r (h.symmetric.pair h.slope).flip ((h.symmetric.half_wave h.slope).comp a o)
    ((h.symmetric.half_current h.slope).comp a o).neg Ioo_subset_Ioc_self Ioc_subset_Icc_self
    (by norm_num) r.right (by simp [opposite,current_start]) i

theorem Regular.matches (h : Region b t) (r : Regular b t f j)
    (i : x ∈ Global.J) : wr b t x=0 := by
  have a := r.left_wave h i
  have d := r.right_wave h i
  unfold cross at a d
  unfold wr cross
  by_cases v : f x=0
  · have q := r.simple _ i v
    rw [v,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,or_iff_right q] at a d
    simp [a,d]
  apply (mul_eq_zero.mp (show f x*(wave b t 1 x*opposite (current b (-t) (otherSlope t)) x -
      current b t 1 x*reflect (wave b (-t) (otherSlope t)) x)=0 from ?_)).resolve_left v
  linear_combination wave b t 1 x*d-reflect (wave b (-t) (otherSlope t)) x*a

theorem Regular.same_nodes (r : Regular b t f j) (s : Regular b t g k) :
    nodes f=nodes g := by
  suffices ∀ {f j g k}, Regular b t f j → Regular b t g k → nodes f ⊆ nodes g from
    Subset.antisymm (this r s) (this s r)
  intro f j g k a c x w
  have e := cross_end a c.toPair c.c c.d Ioo_subset_Icc_self Subset.rfl
    (by unfold Global.I; norm_num) a.left c.left w.1
  rw [cross,w.2,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero,or_iff_right (a.simple _ w.1 w.2)] at e
  exact ⟨w.1,e⟩

theorem Region.resonance (h : Region b t) (v : u.val=param b t 0)
    (w : Nodal.Resonant u n) : wr b t 0=0 := by
  obtain ⟨_,_,r,_⟩ := h.regular v w
  exact r.matches h (by unfold Global.J; norm_num)

theorem Region.unique (h : Region b t) (v : u.val=param b t 0)
    (w : Nodal.Resonant u n) (z : Nodal.Resonant u m) : n=m := by
  obtain ⟨_,_,r,e⟩ := h.regular v w
  obtain ⟨_,_,s,o⟩ := h.regular v z
  rw [← e,← o,r.same_nodes s]

#print axioms Region.resonance
#print axioms Region.unique
end PC3461.Bifurcation
end
