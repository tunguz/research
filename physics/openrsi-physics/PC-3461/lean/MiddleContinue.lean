import MiddleStep
import Mathlib.Analysis.ODE.ExistUnique

/-! Continuation for the polynomial field in SHOT_EXAMPLES.md.

Clamp inputs coordinatewise to extend the field from the certified box
to a bounded globally Lipschitz field. Picard–Lindelöf then gives a solution
on the entire scaled time interval. The error estimate of MiddleStep forces
the new solution to remain in the box, where it solves the original ODE. -/
open Set Real
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Middle

variable {K B L m h R D : ℝ} {n M : ℕ} {w x : State}

theorem bounded_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (x₀ : E) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (lip : ∀ x y, ‖F x - F y‖ ≤ K * ‖x-y‖) (bound : ∀ x, ‖F x‖ ≤ B) :
    ∃ X : ℝ → E, X 0 = x₀ ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (F (X t)) (Icc 0 1) t := by
  have hl : LipschitzWith ⟨K,hK⟩ F := lipschitzWith_iff_norm_sub_le.mpr lip
  let t₀ : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  have hp : IsPicardLindelof (fun _ => F) t₀ x₀ ⟨B,hB⟩ 0 ⟨B,hB⟩ ⟨K,hK⟩ := by
    apply IsPicardLindelof.of_time_independent (fun x _ => bound x) hl.lipschitzOnWith
    simp [t₀]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

def clip (w x : State) : State := fun i => min (max (x i) (-w i)) (w i)

theorem clip_mem (hw : ∀ i, 0 ≤ w i) (x : State) (i : Fin 5) : |clip w x i| ≤ w i := by
  exact abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self (hw i)),min_le_right _ _⟩

theorem clip_eq (hx : ∀ i, |x i| ≤ w i) : clip w x = x := by
  funext i
  unfold clip
  rw [max_eq_left (abs_le.mp (hx i)).1,min_eq_left (abs_le.mp (hx i)).2]

theorem clip_lip (w x y : State) : ‖clip w x - clip w y‖ ≤ ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hd : |x i - y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  apply le_trans (abs_min_sub_min_le_max (max (x i) (-w i)) (w i) (max (y i) (-w i)) (w i))
  exact max_le ((abs_max_sub_max_le_abs _ _ _).trans hd) (by simp)

theorem clipped_lip (hw : ∀ i, 0 ≤ w i) (rows : RowBounds m w L) (x y : State) :
    ‖flow m (clip w x) - flow m (clip w y)‖ ≤ L * ‖x-y‖ :=
  (flow_lip rows (clip_mem hw x) (clip_mem hw y)).trans
    (mul_le_mul_of_nonneg_left (clip_lip w x y) (zero_le_one.trans rows.G))

theorem clipped_scaled_lip (hw : ∀ i, 0 ≤ w i) (rows : RowBounds m w L) (hh : 0 ≤ h)
    (x y : State) :
    ‖h • flow m (clip w x) - h • flow m (clip w y)‖ ≤ h * L * ‖x-y‖ := by
  rw [← smul_sub, norm_smul, norm_of_nonneg hh, mul_assoc]
  exact mul_le_mul_of_nonneg_left (clipped_lip hw rows x y) hh

theorem clipped_exists (hw : ∀ i, 0 ≤ w i) (rows : RowBounds m w L) (hh : 0 ≤ h)
    (x₀ : State) : ∃ X : ℝ → State, X 0 = x₀ ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (h • flow m (clip w (X t))) (Icc 0 1) t := by
  have hL := zero_le_one.trans rows.G
  refine bounded_exists (fun x => h • flow m (clip w x)) x₀ (mul_nonneg hh hL)
    (B := h * (L * ‖w‖ + ‖flow m 0‖)) (by positivity) (clipped_scaled_lip hw rows hh) ?_
  intro x
  rw [norm_smul,norm_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  apply (norm_le_norm_sub_add _ (flow m 0)).trans
  apply add_le_add_left
  have hz : ∀ i, |(0 : State) i| ≤ w i := by simpa using hw
  apply (flow_lip rows (clip_mem hw x) hz).trans
  rw [sub_zero]
  apply mul_le_mul_of_nonneg_left _ hL
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (clip_mem hw x i).trans ((le_abs_self _).trans (norm_le_pi_norm w i))

/-- Exact hypotheses for a certified step. The coefficient of degree n
is the first term not used in computing the derivative of the candidate. -/
structure StepData (m h L D R : ℝ) (n M : ℕ) (w : State)
    (p c : Fin 5 → ℕ → ℝ) : Prop where
  size : 0 ≤ h
  tail : 0 ≤ D
  guard : exp (h*L) * (h*D) / (n+1) < R
  recurrence : ∀ i, ∀ j < n, p i (j+1) = h / (j+1) * c i j
  field : ∀ t ∈ Ico (0:ℝ) 1, ∀ i,
    flow m (candidate n p t) i = ∑ j ∈ Finset.range (n+M), c i j * t^j
  box : ∀ i, (∑ j ∈ Finset.range (n+1), |p i j|) + R ≤ w i
  defect : ∀ i, ∑ j ∈ Finset.range M, |c i (n+j)| ≤ D
  rows : RowBounds m w L

variable {p c : Fin 5 → ℕ → ℝ} (data : StepData m h L D R n M w p c)
include data

theorem candidate_box {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 5) :
    |candidate n p t i| + R ≤ w i := by
  refine le_trans (add_le_add_left ?_ R) (data.box i)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_pow,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

theorem step_radius : 0 < R := by
  have hh := data.size
  have hD := data.tail
  exact lt_of_le_of_lt (by positivity) data.guard

theorem box_nonneg (i : Fin 5) : 0 ≤ w i :=
  le_trans (add_nonneg (abs_nonneg _) (step_radius data).le)
    (candidate_box data (left_mem_Icc.mpr zero_le_one) i)

theorem tube_clip {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : ‖x - candidate n p t‖ < R) : clip w x = x := by
  apply clip_eq
  intro i
  have hd : |x i - candidate n p t i| ≤ ‖x - candidate n p t‖ :=
    norm_le_pi_norm (x - candidate n p t) i
  linarith only [abs_sub_abs_le_abs_sub (x i) (candidate n p t i),hd,hx,candidate_box data ht i]

/-- Every valid step gives a solution to the original polynomial ODE on
the whole closed interval. No local or global existence is assumed. -/
theorem exists_step : ∃ X : ℝ → State, X 0 = (fun i => p i 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (h • flow m (X t)) (Icc 0 1) t) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ‖X t - candidate n p t‖ ≤ exp (h*L)*(h*D)/(n+1) := by
  obtain ⟨X,hX,hd⟩ := clipped_exists (box_nonneg data) data.rows data.size (fun i => p i 0)
  have h0 : X 0 = candidate n p 0 := by
    rw [hX]
    funext i
    simp [candidate,Finset.sum_range_succ']
  have err (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖X t - candidate n p t‖ ≤ exp (h*L)*(h*D)/(n+1) := by
    refine step_error (fun y => flow m (clip w y)) X (candidate n p)
      (fun u i => h * ∑ j ∈ Finset.range n, c i j * u^j)
      le_rfl data.size (zero_le_one.trans data.rows.G) data.tail data.guard
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u _ => (candidate_deriv data.recurrence u).continuousAt.continuousWithinAt)
      (fun u hu => (hd u ⟨hu.1,hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (fun u _ => (candidate_deriv data.recurrence u).hasDerivWithinAt) h0
      (fun _ _ y _ => clipped_lip (box_nonneg data) data.rows y _) ?_ ht
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.le⟩
    rw [tube_clip data (x := candidate n p u) hu' (by simpa using step_radius data)]
    exact tail_defect data.size data.tail hu' (data.field u hu) (fun _ => rfl) data.defect
  refine ⟨X,hX,?_,err⟩
  intro t ht
  have eq := hd t ht
  rw [tube_clip data ht ((err t ht).trans_lt data.guard)] at eq
  exact eq

/-- An existing solution on a prefix agrees there with the full-step
solution. Equality is asserted only on the common domain. -/
theorem continue_step :
    ∃ X : ℝ → State, X 0 = (fun i => p i 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (h • flow m (X t)) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ‖X t - candidate n p t‖ ≤ exp (h*L)*(h*D)/(n+1)) ∧
    ∀ b ≤ (1:ℝ), ∀ Y : ℝ → State, Y 0 = (fun i => p i 0) →
      ContinuousOn Y (Icc 0 b) →
      (∀ t ∈ Ico 0 b, HasDerivWithinAt Y (h • flow m (Y t)) (Ici t) t) →
      EqOn X Y (Icc 0 b) := by
  obtain ⟨X,hX,hd,err⟩ := exists_step data
  refine ⟨X,hX,hd,err,?_⟩
  intro b hb Y hY hcY hdY
  have hK := mul_nonneg data.size (zero_le_one.trans data.rows.G)
  let F : State → State := fun y => h • flow m (clip w y)
  have hl : LipschitzWith ⟨h*L,hK⟩ F :=
    lipschitzWith_iff_norm_sub_le.mpr (clipped_scaled_lip (box_nonneg data) data.rows data.size)
  have hi (t : ℝ) (ht : t ∈ Ico 0 b) : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hb⟩
  have hi' (t : ℝ) (ht : t ∈ Ico 0 b) : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,(hi t ht).2.le⟩
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => univ)
    (fun _ _ => hl.lipschitzOnWith)
    (fun t ht => (hd t ⟨ht.1,ht.2.trans hb⟩).continuousWithinAt.mono
      (fun _ hu => ⟨hu.1,hu.2.trans hb⟩))
    ?_ (fun _ _ => mem_univ _) hcY ?_ (fun _ _ => mem_univ _) (hX.trans hY.symm)
  · intro t ht
    unfold F
    rw [tube_clip data (hi' t ht) ((err t (hi' t ht)).trans_lt data.guard)]
    exact (hd t (hi' t ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem (hi t ht))
  intro t ht
  have bound := recurrence_step Y hb data.size data.tail data.guard hcY hdY
    (fun i => congrFun hY i) data.recurrence (fun u hu => data.field u (hi u hu))
    data.box data.defect data.rows (x := t) ⟨ht.1,ht.2.le⟩
  unfold F
  rw [tube_clip data (hi' t ht) (bound.trans_lt data.guard)]
  exact hdY t ht

omit data in
theorem vary_rows (rows : RowBounds m w L) (a : ℝ) : RowBounds a w (L + |a-m|) := by
  have h := le_add_of_nonneg_right (a := L) (abs_nonneg (a-m))
  refine ⟨rows.G.trans h,?_,rows.r.trans h,rows.u.trans h,rows.v.trans h⟩
  linarith only [rows.A,abs_sub_abs_le_abs_sub a m]

omit data in
theorem vary_amplitude (a m h : ℝ) (hh : 0 ≤ h) (hx : |x 3| ≤ w 3) :
    ‖h • flow a x - h • flow m x‖ ≤ h * (|a-m| * w 3) := by
  rw [← smul_sub, norm_smul, norm_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  have he : 0 ≤ |a-m| * w 3 := mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hx)
  apply (pi_norm_le_iff_of_nonneg he).mpr
  intro i
  fin_cases i
  · change ‖x 1 - x 1‖ ≤ _
    simpa using he
  · change |x 2 * x 1 / 2 + a * x 3 - (x 2 * x 1 / 2 + m * x 3)| ≤ _
    rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · change ‖6 * x 0 - 2 - x 2 * x 2 / 2 - (6 * x 0 - 2 - x 2 * x 2 / 2)‖ ≤ _
    simpa using he
  · change ‖x 2 * x 3 - x 0 * x 4 - (x 2 * x 3 - x 0 * x 4)‖ ≤ _
    simpa using he
  · change ‖10 * x 3 - 3 * (x 2 * x 4) / 2 - (10 * x 3 - 3 * (x 2 * x 4) / 2)‖ ≤ _
    simpa using he

/-- A perturbation in both initial state and amplitude can be certified
from a single nominal Taylor polynomial. The bound on the perturbation
uses the nominal Lipschitz constant only. -/
theorem perturbed_step (a : ℝ) (y : State)
    (guard : gronwallBound ‖y - (fun i => p i 0)‖ (h*L) (h*(|a-m| * w 3)) 1 +
      exp (h*L)*(h*D)/(n+1) < R) :
    ∃ X Y : ℝ → State, X 0 = (fun i => p i 0) ∧ Y 0 = y ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (h • flow m (X t)) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Y (h • flow a (Y t)) (Icc 0 1) t) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ‖X t - candidate n p t‖ ≤ exp (h*L)*(h*D)/(n+1) ∧
      ‖Y t - X t‖ ≤ gronwallBound ‖y - (fun i => p i 0)‖ (h*L) (h*(|a-m| * w 3)) t ∧
      ‖Y t - candidate n p t‖ < R := by
  obtain ⟨X,hX,hdX,err⟩ := exists_step data
  obtain ⟨Y,hY,hdY⟩ :=
    clipped_exists (box_nonneg data) (vary_rows data.rows a) data.size y
  have hh := data.size
  have hw := box_nonneg data
  have hk := mul_nonneg hh (zero_le_one.trans data.rows.G)
  have tri (u v z : State) : ‖u-z‖ ≤ ‖u-v‖ + ‖v-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v z
  have dist (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖Y t - X t‖ ≤ gronwallBound ‖y - (fun i => p i 0)‖ (h*L) (h*(|a-m| * w 3)) t := by
    have hder (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
        HasDerivWithinAt (fun u => Y u - X u)
          (h • flow a (clip w (Y s)) - h • flow m (X s)) (Ici s) s :=
      ((hdY s ⟨hs.1,hs.2.le⟩).sub (hdX s ⟨hs.1,hs.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    have hinit : ‖Y 0 - X 0‖ ≤ ‖y - (fun i => p i 0)‖ := by rw [hX,hY]
    have hbound (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
        ‖h • flow a (clip w (Y s)) - h • flow m (X s)‖ ≤
          h*L * ‖Y s - X s‖ + h*(|a-m| * w 3) := by
      have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
      have hl := clipped_scaled_lip hw data.rows hh (Y s) (X s)
      rw [tube_clip data hs' ((err s hs').trans_lt data.guard)] at hl
      rw [add_comm]
      exact (tri _ _ _).trans (add_le_add
        (vary_amplitude a m h hh (clip_mem hw (Y s) 3)) hl)
    simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s => Y s - X s)
      (fun u hu => (hdY u hu).continuousWithinAt.sub (hdX u hu).continuousWithinAt)
      hder hinit hbound t ht
  have near (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖Y t - candidate n p t‖ < R := by
    have mono := gronwallBound_mono (norm_nonneg (y - (fun i => p i 0)))
      (mul_nonneg hh (mul_nonneg (abs_nonneg (a-m)) (hw 3))) hk ht.2
    apply lt_of_le_of_lt _ guard
    exact (tri _ _ _).trans
      (add_le_add ((dist t ht).trans mono) (err t ht))
  refine ⟨X,Y,hX,hY,hdX,?_,fun t ht => ⟨err t ht,dist t ht,near t ht⟩⟩
  intro t ht
  have eq := hdY t ht
  rw [tube_clip data ht (near t ht)] at eq
  exact eq

open scoped Topology
open Filter

/-- At each certified input, solutions for all sufficiently close inputs
exist on the same closed step and are uniformly close in time. The amplitude
and the five initial coordinates may vary simultaneously. -/
theorem nearby_step :
    ∃ X : ℝ → State, X 0 = (fun i => p i 0) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (h • flow m (X t)) (Icc 0 1) t) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ × State in 𝓝 (m,fun i => p i 0),
      ∃ Y : ℝ → State, Y 0 = z.2 ∧
        (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Y (h • flow z.1 (Y t)) (Icc 0 1) t) ∧
        ∀ t ∈ Icc (0:ℝ) 1, ‖Y t - X t‖ < ε := by
  obtain ⟨X,hX,hdX,_,agree⟩ := continue_step data
  refine ⟨X,hX,hdX,?_⟩
  intro ε hε
  let x₀ : State := fun i => p i 0
  let Δ : ℝ × State → ℝ := fun z =>
    gronwallBound ‖z.2 - x₀‖ (h*L) (h*(|z.1-m| * w 3)) 1
  have hcont : Continuous Δ := by
    unfold Δ gronwallBound
    by_cases hk : h*L = 0
    · simp only [ite_eq_left hk]
      fun_prop
    simp only [ite_eq_right hk]
    fun_prop
  have hzero : Δ (m,x₀) = 0 := by simp [Δ,gronwallBound_ε0_δ0]
  have hsmall : Δ (m,x₀) < min ε (R - exp (h*L)*(h*D)/(n+1)) := by
    rw [hzero]
    exact lt_min hε (sub_pos.mpr data.guard)
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hsmall)] with z hz
  obtain ⟨hs,hr⟩ := lt_min_iff.mp (show Δ z < _ from hz)
  obtain ⟨Z,Y,hZ,hY,hdZ,hdY,err⟩ := perturbed_step data z.1 z.2 (lt_sub_iff_add_lt.mp hr)
  have heq := agree 1 le_rfl Z hZ (fun t ht => (hdZ t ht).continuousWithinAt)
    (fun t ht => (hdZ t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
  refine ⟨Y,hY,hdY,?_⟩
  intro t ht
  rw [heq ht]
  apply lt_of_le_of_lt _ hs
  exact (err t ht).2.1.trans
    (gronwallBound_mono (norm_nonneg _) (mul_nonneg data.size
      (mul_nonneg (abs_nonneg _) (box_nonneg data 3)))
      (mul_nonneg data.size (zero_le_one.trans data.rows.G)) ht.2)

#print axioms bounded_exists
#print axioms clip_mem
#print axioms clip_eq
#print axioms clip_lip
#print axioms clipped_lip
#print axioms clipped_scaled_lip
#print axioms clipped_exists
#print axioms candidate_box
#print axioms step_radius
#print axioms box_nonneg
#print axioms tube_clip
#print axioms exists_step
#print axioms continue_step
#print axioms vary_rows
#print axioms vary_amplitude
#print axioms perturbed_step
#print axioms nearby_step

end PC3461.Projection.Middle
