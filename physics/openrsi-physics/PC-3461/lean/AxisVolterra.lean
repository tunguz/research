import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Segment

/- A Volterra operator on complex-valued functions. The first three
   coordinates use a chosen initial point. The last uses a radial
   integral with mass 1/3, absorbed in the normalized rule. -/
open Set Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Volterra

abbrev E := Fin 4 → ℂ

/-- A segment for integration, possibly the entire closed disk. -/
structure Region (r : ℝ) where
  D : Set ℂ
  start : ℂ
  origin : (0 : ℂ) ∈ D
  initial : start ∈ D
  cv : Convex ℝ D
  compact : IsCompact D
  radius : ∀ x ∈ D, ‖x‖ ≤ r
  span : ∀ x ∈ D, ‖x - start‖ ≤ r

variable {r : ℝ}
instance (B : Region r) : CompactSpace B.D := isCompact_iff_compactSpace.mp B.compact

def disk (r : ℝ) (hr : 0 ≤ r) : Region r where
  D := closedBall 0 r
  start := 0
  origin := mem_closedBall_self hr
  initial := mem_closedBall_self hr
  cv := convex_closedBall _ _
  compact := isCompact_closedBall _ _
  radius := fun _ h => mem_closedBall_zero_iff.mp h
  span := fun _ h => by simpa using (mem_closedBall_zero_iff.mp h : ‖_‖ ≤ r)

def backward (r : ℝ) (hr : 0 ≤ r) : Region r where
  D := segment ℝ 0 (r:ℂ)
  start := r
  origin := left_mem_segment _ _ _
  initial := right_mem_segment _ _ _
  cv := convex_segment _ _
  compact := by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  radius := fun x h => by
    have hh : x ∈ closedBall (0:ℂ) r := (convex_closedBall _ _).segment_subset
      (mem_closedBall_self hr) (by simp [mem_closedBall,abs_of_nonneg hr]) h
    exact mem_closedBall_zero_iff.mp hh
  span := fun x h => by
    have hh : x ∈ closedBall (r:ℂ) r := (convex_closedBall _ _).segment_subset
      (by simp [mem_closedBall,abs_of_nonneg hr]) (mem_closedBall_self hr) h
    rwa [mem_closedBall, dist_eq_norm_sub] at hh

abbrev Field := ℂ → ℂ → E → E

/-- The first two arguments are the integration variable and t − start.
The argument u contains the four unknowns divided by their sup bounds. -/
structure Rule (r k : ℝ) (F : Field) : Prop where
  k0 : 0 ≤ k
  k1 : k < 1
  bounded : ∀ t Δ u, ‖t‖ ≤ r → ‖Δ‖ ≤ r → ‖u‖ ≤ 1 → ∀ i, ‖F t Δ u i‖ ≤ 1
  lip : ∀ t Δ u v, ‖t‖ ≤ r → ‖Δ‖ ≤ r → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    ∀ i, ‖F t Δ u i - F t Δ v i‖ ≤ k * ‖u-v‖
  cont : ∀ {X : Type} [TopologicalSpace X] (t Δ : X → ℂ) (u : X → E),
    Continuous t → Continuous Δ → Continuous u →
    (∀ x, ‖t x‖ ≤ r) → (∀ x, ‖Δ x‖ ≤ r) → (∀ x, ‖u x‖ ≤ 1) →
    ∀ i, Continuous fun x => F (t x) (Δ x) (u x) i

def weight (i : Fin 4) (z : ℝ) : ℝ := if i = 3 then 3 * z^2 else 1

theorem mass (i : Fin 4) : (∫ z in (0:ℝ)..1, weight i z) = 1 := by
  by_cases h : i = 3
  · simp only [weight, ite_eq_left h, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · simp [weight,h]

theorem weight_cont (i : Fin 4) : Continuous (weight i) := by
  unfold weight
  by_cases h : i = 3 <;> simp [h] <;> fun_prop

theorem avg_bound {f : ℝ → ℂ} {M : ℝ} (i : Fin 4) (h : ∀ z, ‖f z‖ ≤ M) :
    ‖∫ z in (0:ℝ)..1, (weight i z:ℂ) * f z‖ ≤ M := by
  calc
    _ ≤ ∫ z in (0:ℝ)..1, weight i z * M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · apply Filter.Eventually.of_forall
        intro z _
        have hw : 0 ≤ weight i z := by unfold weight; split <;> positivity
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (h z) hw
      · exact ((weight_cont i).mul continuous_const).intervalIntegrable _ _
    _ = M := by rw [intervalIntegral.integral_mul_const, mass, one_mul]

def base (B : Region r) (i : Fin 4) : ℂ := if i = 3 then 0 else B.start

def theta (z : ℝ) : ℝ := projIcc 0 1 zero_le_one z

def sample (B : Region r) (i : Fin 4) (x : B.D) (z : ℝ) : B.D :=
  ⟨(1 - theta z) • base B i + theta z • x.val, by
    have h : base B i ∈ B.D := by unfold base; split; exact B.origin; exact B.initial
    have hz : theta z ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one z).property
    exact B.cv h x.property (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel _ _)⟩

theorem sample_cont (B : Region r) (i : Fin 4) :
    Continuous fun xz : B.D × ℝ => sample B i xz.1 xz.2 := by
  have ht : Continuous theta := continuous_subtype_val.comp continuous_projIcc
  unfold sample
  fun_prop

abbrev Ball (B : Region r) := ↥(closedBall (0 : C(B.D,E)) 1)

variable {B : Region r} {F : Field} {k : ℝ}

theorem in_ball (u : Ball B) (x : B.D) : ‖u.val x‖ ≤ 1 :=
  (u.val.norm_coe_le_norm x).trans (mem_closedBall_zero_iff.mp u.property)

def atPoint (F : Field) (u : Ball B) (i : Fin 4) (x : B.D) (z : ℝ) : ℂ :=
  let y := sample B i x z
  F y.val (x.val-B.start) (u.val y) i

def integrand (F : Field) (u : Ball B) (i : Fin 4) (x : B.D) (z : ℝ) : ℂ :=
  (weight i z:ℂ) * atPoint F u i x z

theorem integrand_cont (H : Rule r k F) (u : Ball B) (i : Fin 4) :
    Continuous (Function.uncurry (integrand F u i)) := by
  have h := sample_cont B i
  exact (Complex.continuous_ofReal.comp ((weight_cont i).comp continuous_snd)).mul
    (H.cont _ _ _ (continuous_subtype_val.comp h)
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
    (u.val.continuous.comp h) (fun _ => B.radius _ (Subtype.property _))
    (fun xz => B.span xz.1 xz.1.property) (fun _ => in_ball u _) i)

def step (H : Rule r k F) (u : Ball B) : Ball B := by
  let f : C(B.D,E) :=
    ⟨fun x i => ∫ z in (0:ℝ)..1, integrand F u i x z, continuous_pi fun i =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (integrand_cont H u i) 0 1⟩
  refine ⟨f, mem_closedBall_zero_iff.mpr ((f.norm_le zero_le_one).mpr ?_)⟩
  intro x
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply avg_bound (f := atPoint F u i x) i
  intro z
  exact H.bounded _ _ _ (B.radius _ (sample B i x z).property)
    (B.span _ x.property) (in_ball _ _) i

theorem contract (B : Region r) (H : Rule r k F) :
    ContractingWith ⟨k,H.k0⟩ (step H : Ball B → Ball B) := by
  refine ⟨H.k1, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  change dist (step H u).val (step H v).val ≤ k * dist u.val v.val
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  have hn := mul_nonneg H.k0 (norm_nonneg (u.val - v.val))
  refine (ContinuousMap.norm_le _ hn).mpr ?_
  intro x
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  change ‖(∫ z in (0:ℝ)..1, integrand F u i x z) -
    ∫ z in (0:ℝ)..1, integrand F v i x z‖ ≤ _
  have hi (w : Ball B) : Continuous (integrand F w i x) :=
    (integrand_cont H w i).comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_sub ((hi u).intervalIntegrable _ _) ((hi v).intervalIntegrable _ _)]
  simp only [integrand, ← mul_sub]
  apply avg_bound
  intro z
  let y := sample B i x z
  exact (H.lip _ _ _ _ (B.radius _ y.property) (B.span _ x.property)
    (in_ball u y) (in_ball v y) i).trans
    (mul_le_mul_of_nonneg_left ((u.val-v.val).norm_coe_le_norm y) H.k0)

def IntegralSolution (F : Field) (u : Ball B) : Prop :=
  ∀ x i, u.val x i = ∫ z in (0:ℝ)..1, integrand F u i x z

theorem unique (B : Region r) (H : Rule r k F) :
    ∃! u : Ball B, IntegralSolution F u := by
  let : CompleteSpace (Ball B) := isClosed_closedBall.isComplete.completeSpace_coe
  let : Nonempty (Ball B) := ⟨⟨0,mem_closedBall_self zero_le_one⟩⟩
  let hc := contract B H
  refine ⟨hc.fixedPoint (step H), ?_, ?_⟩
  · intro x i
    exact congrArg (fun u : Ball B => u.val x i) hc.fixedPoint_isFixedPt.eq.symm
  intro u hu
  apply hc.fixedPoint_unique
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact funext fun i => (hu x i).symm

#print axioms mass
#print axioms avg_bound
#print axioms contract
#print axioms unique
end PC3461.Projection.Volterra
