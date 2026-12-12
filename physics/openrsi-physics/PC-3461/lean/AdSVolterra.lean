import AdSDisk

/- State U, algebraic source S, averaged source V. No division by the
independent variable occurs, even in the existence proof. -/
open Metric Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSVolterra
open AdSDisk AdSAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E]

def rhs (S : E → E) (D : E × E → E) (f : ℂ → E) (z : ℂ) : E :=
  D (f z, avg (S ∘ f) z)

structure Local (S : E → E) (D : E × E → E) (a : E) (b δ L J M : ℝ) : Prop where
  ds : DifferentiableOn ℂ S (closedBall a b)
  dd : DifferentiableOn ℂ D (closedBall (a,S a) δ)
  maps : MapsTo S (closedBall a b) (closedBall (S a) δ)
  small : b ≤ δ
  ls : ∀ x ∈ closedBall a b, ∀ y ∈ closedBall a b, dist (S x) (S y) ≤ L*dist x y
  ld : ∀ x ∈ closedBall (a,S a) δ, ∀ y ∈ closedBall (a,S a) δ, dist (D x) (D y) ≤ J*dist x y
  m : ∀ x ∈ closedBall (a,S a) δ, ‖D x‖ ≤ M
  lpos : 0 ≤ L
  jpos : 0 ≤ J

variable {a : E} {r b δ L J M : ℝ} {S : E → E} {D : E × E → E}

omit [CompleteSpace E] [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E] in
theorem local_bounds (hs : ContDiffAt ℂ 1 S a) (hd : ContDiffAt ℂ 1 D (a,S a)) :
    ∃ b δ L J M : ℝ, 0 < b ∧ 0 < M ∧ Local S D a b δ L J M := by
  obtain ⟨j,t,ht,hj⟩ := hd.exists_lipschitzOnWith
  obtain ⟨l,u,hu,hl⟩ := hs.exists_lipschitzOnWith
  let M := ‖D (a,S a)‖ + 1
  have dv : ∀ᶠ x in 𝓝 (a,S a), x ∈ t ∧ DifferentiableAt ℂ D x ∧ ‖D x‖ ≤ M := by
    have hv : ‖D (a,S a)‖ < M := by unfold M; linarith
    filter_upwards [ht,hd.eventually (by simp),hd.continuousAt.norm.eventually
      (gt_mem_nhds hv)] with x hx dx mx
    exact ⟨hx,dx.differentiableAt (by simp),le_of_lt mx⟩
  obtain ⟨δ,hδ,dv'⟩ := nhds_basis_closedBall.mem_iff.mp dv
  have sv : ∀ᶠ x in 𝓝 a, x ∈ u ∧ DifferentiableAt ℂ S x ∧ S x ∈ closedBall (S a) δ := by
    filter_upwards [hu,hs.eventually (by simp),hs.continuousAt
      (closedBall_mem_nhds (S a) hδ)] with x hx dx sx
    exact ⟨hx,dx.differentiableAt (by simp),sx⟩
  obtain ⟨B,hB,sv'⟩ := nhds_basis_closedBall.mem_iff.mp sv
  have sub := closedBall_subset_closedBall (x := a) (min_le_left B δ)
  refine ⟨min B δ,δ,l,j,M,lt_min hB hδ,by unfold M; positivity,?_⟩
  exact ⟨fun _ hx => (sv' (sub hx)).2.1.differentiableWithinAt,
    fun _ hx => (dv' hx).2.1.differentiableWithinAt,
    fun _ hx => (sv' (sub hx)).2.2,min_le_right _ _,
    fun x hx y hy => hl.dist_le_mul x (sv' (sub hx)).1 y (sv' (sub hy)).1,
    fun x hx y hy => hj.dist_le_mul x (dv' hx).1 y (dv' hy).1,
    fun _ hx => (dv' hx).2.2,l.coe_nonneg,j.coe_nonneg⟩

variable {f g : ℂ → E}

omit [StarModule ℂ E] in
theorem Local.avg_reg (h : Local S D a b δ L J M)
    (rs : ∀ u, star u = u → star (S u) = S u) (hr : 0 < r) (hf : InBox a b r f) :
    Regular r (avg (S ∘ f)) := by
  apply Regular.avg _ hr
  exact ⟨h.ds.continuousOn.comp hf.cont hf.box,
    h.ds.comp hf.diff (fun _ hx => hf.box (ball_subset_closedBall hx)),
    fun x hx => rs _ (hf.real x hx)⟩

omit [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E] in
theorem Local.range (h : Local S D a b δ L J M) (hf : InBox a b r f) :
    MapsTo (fun z => (f z,avg (S ∘ f) z)) (closedBall 0 r) (closedBall (a,S a) δ) := by
  intro z hz
  have he : ‖avg (S ∘ f) z - avg (fun _ => S a) z‖ ≤ δ := by
    apply AdSAverage.delta (h.ds.continuousOn.comp hf.cont hf.box) continuousOn_const _ hz
    intro w hw
    rw [← dist_eq_norm]
    exact h.maps (hf.box hw)
  have ec : avg (fun _ => S a) z = S a := by simp [avg,intervalIntegral.integral_const]
  rw [ec,← dist_eq_norm] at he
  exact max_le ((mem_closedBall.mp (hf.box hz)).trans h.small) he

omit [StarModule ℂ E] in
theorem Local.bounds (h : Local S D a b δ L J M)
    (rs : ∀ u, star u = u → star (S u) = S u)
    (rd : ∀ u v, star u = u → star v = v → star (D (u,v)) = D (u,v)) (hr : 0 < r) :
    Bounds (rhs S D) a b r (J * max 1 L) M := by
  constructor
  · intro f hf
    have av := h.avg_reg rs hr hf
    exact ⟨h.dd.continuousOn.comp (hf.cont.prodMk av.cont) (h.range hf),
      h.dd.comp (hf.diff.prodMk av.diff) (fun _ hx => h.range hf (ball_subset_closedBall hx)),
      fun x hx => rd _ _ (hf.real x hx) (av.real x hx)⟩
  · exact fun _ hf _ hz => h.m _ (h.range hf hz)
  intro f g hf hg m hm bound z hz
  refine (h.ld _ (h.range hf hz) _ (h.range hg hz)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.jpos
  rw [Prod.dist_eq]
  apply max_le
  · exact (bound z hz).trans (le_mul_of_one_le_left hm (le_max_left _ _))
  · rw [dist_eq_norm]
    refine (AdSAverage.delta (h.ds.continuousOn.comp hf.cont hf.box)
      (h.ds.continuousOn.comp hg.cont hg.box) (M := L*m) ?_ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
    intro w hw
    rw [← dist_eq_norm]
    exact (h.ls _ (hf.box hw) _ (hg.box hw)).trans
      (mul_le_mul_of_nonneg_left (bound w hw) h.lpos)

/-- Uniform disk and state box for all nearby real initial data. -/
theorem family (hs : ContDiffAt ℂ 1 S a) (hd : ContDiffAt ℂ 1 D (a,S a))
    (rs : ∀ u, star u = u → star (S u) = S u)
    (rd : ∀ u v, star u = u → star v = v → star (D (u,v)) = D (u,v)) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ y : E, dist y a ≤ b/2 → star y = y →
      ∃ U V : ℂ → E, InBox a b r U ∧ Regular r V ∧
        U 0 = y ∧ V 0 = S (U 0) ∧
        (∀ z ∈ ball (0:ℂ) r, HasDerivAt U (D (U z,V z)) z) ∧
        (∀ z ∈ ball (0:ℂ) r, HasDerivAt (fun w => w • V w) (S (U z)) z) ∧
        ∀ n : ℕ, ∀ z ∈ closedBall (0:ℂ) r,
          dist ((update (rhs S D) y)^[n] (fun _ => y) z) (U z) ≤ 2*b*(1/2)^n := by
  obtain ⟨b,δ,L,J,M,hb,hm,h⟩ := local_bounds hs hd
  let A := J * max 1 L
  have hA : 0 ≤ A := mul_nonneg h.jpos (le_max_of_le_left zero_le_one)
  let r := min (b/2/M) ((1/2)/(A+1))
  have hr : 0 < r := by unfold r; positivity
  have hM : r*M ≤ b/2 := (le_div_iff₀ hm).mp (min_le_left _ _)
  have hL : r*A ≤ 1/2 := by
    have le : r*(A+1) ≤ 1/2 := (le_div_iff₀ (by positivity : 0 < A+1)).mp (min_le_right _ _)
    linarith
  refine ⟨b,r,hb,hr,?_⟩
  intro y hy hys
  obtain ⟨f,hf,_,hz,df,err⟩ := solve (h.bounds rs rd hr) hr hb hM hL hy hys
  have c := h.ds.continuousOn.comp hf.cont hf.box
  have d := h.ds.comp hf.diff (fun _ hx => hf.box (ball_subset_closedBall hx))
  exact ⟨f,avg (S ∘ f),hf,h.avg_reg rs hr hf,hz,avg_zero _,df,
    fun _ hx => primitive hr c d hx,err⟩

#print axioms local_bounds
#print axioms Local.bounds
#print axioms family
end PC3461.AdSVolterra
end
