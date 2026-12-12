import AdSPicard
import AdSAverage

/- Solve a regular integral equation on a complex disk. The operator on
the right can depend on the entire radial segment. The center and the
initial value need not agree, so the same disk works for nearby data. -/
open Metric Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSDisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [StarAddMonoid E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E]

structure Regular (r : ℝ) (f : ℂ → E) : Prop where
  cont : ContinuousOn f (closedBall 0 r)
  diff : DifferentiableOn ℂ f (ball 0 r)
  real : ∀ x : ℝ, (x : ℂ) ∈ closedBall 0 r → star (f x) = f x

structure InBox (a : E) (b r : ℝ) (f : ℂ → E) : Prop extends Regular r f where
  box : MapsTo f (closedBall 0 r) (closedBall a b)

variable {a y : E} {r b L M : ℝ} {f g : ℂ → E}

omit [StarModule ℂ E] in
theorem Regular.avg (h : Regular r f) (hr : 0 < r) :
    Regular r (AdSAverage.avg f) := by
  exact ⟨AdSAverage.cont h.cont,AdSAverage.diff hr h.cont h.diff,
    fun _ hx => AdSAverage.real h.cont h.real hx⟩

omit [StarModule ℝ E] [StarModule ℂ E] in
theorem InBox.limit {U : ℕ → ℂ → E} (hu : ∀ n, InBox a b r (U n))
    (h : TendstoUniformlyOn U f atTop (closedBall 0 r)) : InBox a b r f := by
  refine ⟨⟨h.continuousOn (Eventually.of_forall (fun n => (hu n).cont)).frequently,
    (h.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall (fun n => (hu n).diff)) isOpen_ball, ?_⟩,?_⟩
  · intro x hx
    have hc : IsClosed {u : E | star u = u} := isClosed_eq continuous_star continuous_id
    exact hc.mem_of_tendsto (h.tendsto_at hx) (Eventually.of_forall (fun n => (hu n).real x hx))
  · intro z hz
    exact isClosed_closedBall.mem_of_tendsto (h.tendsto_at hz)
      (Eventually.of_forall (fun n => (hu n).box hz))

def update (T : (ℂ → E) → ℂ → E) (y : E) (f : ℂ → E) (z : ℂ) : E :=
  y + z • AdSAverage.avg (T f) z

structure Bounds (T : (ℂ → E) → ℂ → E) (a : E) (b r L M : ℝ) : Prop where
  reg : ∀ f, InBox a b r f → Regular r (T f)
  bound : ∀ f, InBox a b r f → ∀ z ∈ closedBall (0:ℂ) r, ‖T f z‖ ≤ M
  lip : ∀ f g, InBox a b r f → InBox a b r g → ∀ m : ℝ, 0 ≤ m →
    (∀ z ∈ closedBall (0:ℂ) r, dist (f z) (g z) ≤ m) →
    ∀ z ∈ closedBall (0:ℂ) r, dist (T f z) (T g z) ≤ L*m

variable {T : (ℂ → E) → ℂ → E}

omit [CompleteSpace E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E] in
theorem Bounds.control (h : Bounds T a b r L M)
    (hM : r*M ≤ b/2) (hf : InBox a b r f) (y : E) {z : ℂ} (hz : z ∈ closedBall 0 r) :
    dist (update T y f z) y ≤ b/2 := by
  rw [update,dist_eq_norm,add_sub_cancel_left,norm_smul]
  exact (mul_le_mul (mem_closedBall_zero_iff.mp hz) (AdSAverage.bound
    (h.reg f hf).cont (h.bound f hf) hz) (norm_nonneg _) (norm_nonneg z |>.trans
      (mem_closedBall_zero_iff.mp hz))).trans hM

omit [CompleteSpace E] [StarModule ℝ E] [StarModule ℂ E] [ContinuousStar E] in
theorem Bounds.contract (h : Bounds T a b r L M) (hL : r*L ≤ 1/2) (y : E)
    (f g : ℂ → E) (hf : InBox a b r f) (hg : InBox a b r g) (m : ℝ) (hm : 0 ≤ m)
    (he : ∀ z ∈ closedBall (0:ℂ) r, dist (f z) (g z) ≤ m) (z : ℂ)
    (hz : z ∈ closedBall (0:ℂ) r) : dist (update T y f z) (update T y g z) ≤ m/2 := by
  have hb (w : ℂ) (hw : w ∈ closedBall 0 r) : ‖T f w - T g w‖ ≤ L*m := by
    rw [← dist_eq_norm]
    exact h.lip f g hf hg m hm he w hw
  have avg := AdSAverage.delta (h.reg _ hf).cont (h.reg _ hg).cont hb hz
  rw [update,update,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul]
  have nr := mem_closedBall_zero_iff.mp hz
  calc
    _ ≤ r * (L*m) := mul_le_mul nr avg (norm_nonneg _) ((norm_nonneg _).trans nr)
    _ ≤ m/2 := by rw [← mul_assoc]; linarith [mul_le_mul_of_nonneg_right hL hm]

theorem solve (h : Bounds T a b r L M) (hr : 0 < r) (hb : 0 < b)
    (hM : r*M ≤ b/2) (hL : r*L ≤ 1/2) (hy : dist y a ≤ b/2) (ys : star y = y) :
    ∃ f, InBox a b r f ∧ EqOn f (update T y f) (closedBall 0 r) ∧ f 0 = y ∧
      (∀ z ∈ ball (0:ℂ) r, HasDerivAt f (T f z) z) ∧
      ∀ n : ℕ, ∀ z ∈ closedBall (0:ℂ) r,
        dist ((update T y)^[n] (fun _ => y) z) (f z) ≤ 2*b*(1/2)^n := by
  have start : InBox a b r (fun _ => y) :=
    ⟨⟨continuousOn_const,differentiableOn_const _, fun _ _ => ys⟩, fun _ _ => hy.trans (by linarith)⟩
  have step (f : ℂ → E) (hf : InBox a b r f) : InBox a b r (update T y f) := by
    have reg := (h.reg _ hf).avg hr
    refine ⟨⟨continuousOn_const.add (continuousOn_id.smul reg.cont),
      (differentiableOn_const _).add (differentiableOn_id.smul reg.diff),?_⟩,?_⟩
    · intro x hx
      rw [update,star_add,ys,star_smul,reg.real x hx]
      simp
    · intro x hx
      rw [mem_closedBall]
      exact (dist_triangle _ y _).trans ((add_le_add
        (h.control hM hf y hx) hy).trans (by linarith))
  have first (x : ℂ) (hx : x ∈ closedBall (0:ℂ) r) :
      dist y (update T y (fun _ => y) x) ≤ b :=
    (dist_comm _ _).le.trans ((h.control hM start y hx).trans (by linarith))
  obtain ⟨f,hf,eq,eta⟩ := AdSPicard.fixed hb start step first (h.contract hL y)
    (fun _ _ hu ht => InBox.limit hu ht)
  refine ⟨f,hf,eq,?_,?_,eta⟩
  · simpa [update] using eq (mem_closedBall_self hr.le)
  · intro z hz
    have ht := h.reg f hf
    refine ((AdSAverage.primitive hr ht.cont ht.diff hz).const_add y).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun _ hx => eq (ball_subset_closedBall hx)

#print axioms solve
end PC3461.AdSDisk
end
