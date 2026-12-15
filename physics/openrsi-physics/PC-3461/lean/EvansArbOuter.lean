import EvansArbAssembly
import EvansArbArrays
import EvansPolyOps

/-! Construct the degree-116 outer trial, its analytic residual identity and
a continuous family of exact end values from the concrete scaled arrays.
The coefficient magnitudes in the residual still require arithmetic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace PC3461.Evans.Arb
open Horizon (PF poly)

/-- Inverse of the outer scaling (weights from 1,1,1/2,1/2), applied to
the trace-free, transverse solution in the original coframe. -/
def outerInitial (a : Infinity.Free) (s : Rate) : Horizon.Jet :=
  Infinity.scale ![1,1,2,2,1,2,2,4,4,4] (Infinity.seed (w s.val) a)

theorem outer_initial_cont (a : Infinity.Free) : Continuous (outerInitial a) := by
  have h : Continuous (fun s : Rate => w s) := by unfold w; fun_prop
  have hv : Continuous (fun s : Rate => Junction.ttLift (w s) a) :=
    continuous_pi fun i => (Junction.tt_lift_continuous a i).comp h
  exact (Infinity.scale _).continuous.comp (hv.prodMk ((continuous_const (y := (-2:ℝ))).smul hv))

theorem outer_initial_kernel (a : Infinity.Free) (s : Rate) :
    Infinity.M₀ (outerInitial a s) = 0 := by
  rw [outerInitial, Infinity.scale_commute, (Infinity.kernel_iff _).mpr
    (show (Infinity.seed (w s.val) a).2 = (-2:ℝ) • (Infinity.seed (w s.val) a).1 from rfl),
    map_zero]

/-- The numerator of the defect, before division by the common denominator. -/
def outerDefect (s : Rate) (T : ℝ → Horizon.Jet) (t : ℝ) : Horizon.Jet :=
  f .outer s t • (Infinity.M₀ (T t) - t • deriv T t) +
    t • poly (C .outer s) t (T t)

private theorem step_defect (s : Rate) (T : ℝ → Horizon.Jet) (hd : Differentiable ℝ T)
    (n : ℕ) (a : Horizon.Jet) (t : ℝ) :
    outerDefect s (fun u => T u + u^(n+1) • a) t = outerDefect s T t +
      t^(n+1) • (f .outer s t • (-Infinity.left ((n:ℝ)+1) a) +
        t • poly (C .outer s) t a) := by
  have h := (hd t).hasDerivAt.add ((hasDerivAt_pow (n+1) t).smul_const a)
  unfold outerDefect
  have he : deriv (fun u => T u + u^(n+1) • a) t =
      deriv T t + (↑(n+1) * t^(n+1-1) : ℝ) • a := h.deriv
  rw [he, Infinity.left]
  simp only [Nat.cast_succ, Nat.add_sub_cancel, map_add, map_smul]
  module

theorem outer_stages (a : Infinity.Free) (n : ℕ) :
    ∃ (T R : Rate → ℝ → Horizon.Jet), PF T ∧ PF R ∧
      (∀ s, T s 0 = outerInitial a s) ∧
      (∀ s, ∃ q : Fin (n+1) → Horizon.Jet, T s = poly q) ∧
      ∀ s t, outerDefect s (T s) t = t^(n+1) • R s t := by
  have hC : PF (fun s => poly (C .outer s)) := PF.poly (C_cont .outer)
  have hf : PF (f .outer) := PF.poly (den_cont .outer)
  induction n with
  | zero =>
    refine ⟨_,_,PF.const _ (outer_initial_cont a),
      hC.apply_const (outer_initial_cont a),fun s => rfl,?_,?_⟩
    · intro s
      refine ⟨fun _ => outerInitial a s, ?_⟩
      funext t
      simp [poly]
    · intro s t
      simp [outerDefect, outer_initial_kernel]
  | succ n ih =>
    obtain ⟨T,R,hT,hR,h0,hdegree,he⟩ := ih
    let u (s : Rate) := Infinity.solve ((n:ℝ)+1) (R s 0)
    have hu : Continuous u := by
      have hc := hR.at_t 0
      have hm := Infinity.M₀.continuous_of_finiteDimensional.comp hc
      exact (continuous_const (y := ((n:ℝ)+1)⁻¹)).smul
        (hc.add ((continuous_const (y := ((n:ℝ)+1+2)⁻¹)).smul hm))
    have hu' (s : Rate) : Infinity.left ((n:ℝ)+1) (u s) = R s 0 :=
      Infinity.left_solve (by positivity) _
    have hnew := (hR.add (hf.smul_const (hR.at_t 0).neg)).add (hC.apply_const hu).shift
    obtain ⟨G,hG,heG⟩ := hnew.tail
    refine ⟨_,G,hT.add (PF.power (n+1) hu),hG,?_,?_,?_⟩
    · intro s
      simp [h0]
    · intro s
      obtain ⟨q,hq⟩ := hdegree s
      refine ⟨Fin.snoc (α := fun _ => Horizon.Jet) q (u s), ?_⟩
      funext t
      rw [hq]
      unfold poly
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    · intro s t
      have hstep := step_defect s (T s) ((hT.at_rate s).smooth.differentiable (by simp)) n (u s) t
      have hz := heG s t
      simp only [f_zero, one_smul, zero_smul, add_zero, Pi.neg_apply, add_neg_cancel, zero_add] at hz
      rw [hstep, he, hu', pow_succ t (n+1), mul_smul, ← hz, smul_add]
      module

private theorem outer_equation {l : ℕ} {s : Rate} {T : ℝ → Horizon.Jet}
    {A : Fin l → Horizon.Jet}
    (he : ∀ t, outerDefect s T t = t^(116+1) • poly A t) :
    Horizon.Residual (generator .outer s) (speed .outer) (index .outer)
      (fun t => f .outer s t.val) (C .outer s) A T := by
  intro t _
  have hp : 0 < f .outer s t.val := zero_lt_one.trans_le (f_bound _ _ t.property.1.le)
  change -(-Infinity.M₀ (T t.val)) +
    t.val • ((f .outer s t.val)⁻¹ • poly (C .outer s) t.val (T t.val)) -
    t.val • deriv T t.val = t.val^(116+1) • ((f .outer s t.val)⁻¹ • poly A t.val)
  rw [neg_neg, smul_comm (t.val^(116+1)), ← he, outerDefect, smul_add,
    inv_smul_smul₀ hp.ne']
  module

/-- Every choice of free transverse-traceless outer amplitudes has a
degree-at-most-116 trial and a continuous residual array. -/
theorem outer_degree (a : Infinity.Free) :
    ∃ p : PolynomialInput .outer, PF p.T ∧
      (∀ s, p.T s 0 = outerInitial a s) ∧
      (∀ s, ∃ q : Fin 117 → Horizon.Jet, p.T s = poly q) := by
  obtain ⟨T,R,hT,hR,h0,hdegree,he⟩ := outer_stages a 116
  obtain ⟨l,A,hc,hp⟩ := pf_array hR
  refine ⟨⟨l,A,T,fun s => (hT.at_rate s).smooth.differentiable (by simp),
    fun s => outer_equation ?_,hT.at_t 1,hc⟩,hT,h0,hdegree⟩
  intro t
  rw [he, hp]

theorem outer_input (a : Infinity.Free) :
    ∃ p : PolynomialInput .outer, PF p.T ∧ ∀ s, p.T s 0 = outerInitial a s := by
  obtain ⟨p,hp,h0,_⟩ := outer_degree a
  exact ⟨p,hp,h0⟩

#print axioms outer_degree
#print axioms outer_input
#print axioms outer_initial_cont
#print axioms outer_initial_kernel
#print axioms outer_stages
end PC3461.Evans.Arb
