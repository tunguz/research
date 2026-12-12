import Comparison

/- Scalar and pointwise algebraic parts of the non-Kerr proof.
   See NON_KERR.md for the arguments on the five-dimensional manifold. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NonKerr
open Reduction

/-- In a constant-volume coordinate, this is the coefficient of
d|grad G|² - (div grad G) dG, with A the squared norm of dx. -/
def diagnostic (A G : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => A y * (deriv G y)^2) x -
  deriv (fun y => A y * deriv G y) x * deriv G x

theorem diagnostic_formula {A G : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ A x) (hG : DifferentiableAt ℝ (deriv G) x) :
    diagnostic A G x = A x * deriv G x * iteratedDeriv 2 G x := by
  rw [diagnostic, (hA.hasDerivAt.fun_mul (hG.hasDerivAt.fun_pow 2)).deriv,
    (hA.hasDerivAt.fun_mul hG.hasDerivAt).deriv, iteratedDeriv_succ, iteratedDeriv_one]
  norm_num
  ring

/-- Includes constant warp and arbitrary affine volume normalizations. -/
theorem affine_diagnostic {A : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ A x) (a b : ℝ) :
    diagnostic A (fun y => a + b*y) x = 0 := by
  have h : deriv (fun y : ℝ => a + b*y) = fun _ => b := by
    funext t
    rw [deriv_const_add, deriv_const_mul_id]
  rw [diagnostic_formula hA (by rw [h]; exact differentiableAt_const _),
    iteratedDeriv_succ, iteratedDeriv_one, h, deriv_const']
  simp

/-- No open interval can have identically zero diagnostic. This deals
with critical points of G without ever dividing by its first derivative. -/
theorem local_obstruction {a b : ℝ} {A G : ℝ → ℝ} (hab : a < b)
    (ha : ∀ x ∈ Ioo a b, 0 < A x)
    (hd : ∀ x ∈ Ioo a b, diagnostic A G x = A x * deriv G x * iteratedDeriv 2 G x)
    (hc : ContinuousOn (iteratedDeriv 2 G) (Ioo a b))
    (ht : ∀ x ∈ Ioo a b, 0 < iteratedDeriv 3 G x) :
    ∃ x ∈ Ioo a b, diagnostic A G x ≠ 0 := by
  by_contra! he
  have hz (x : ℝ) (hx : x ∈ Ioo a b) : iteratedDeriv 2 G x = 0 := by
    by_contra hn
    have hv : deriv G =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx,
        (hc.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually_ne hn] with y hy hne
      have eq := (hd y hy).symm.trans (he y hy)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hne)).resolve_left (ha y hy).ne'
    apply hn
    rw [iteratedDeriv_succ, iteratedDeriv_one, hv.deriv_eq, deriv_const']
  obtain ⟨x, hx⟩ := exists_between hab
  have hv : iteratedDeriv 2 G =ᶠ[𝓝 x] (fun _ => 0) :=
    (isOpen_Ioo.eventually_mem hx).mono hz
  have hpos := ht x hx
  rw [iteratedDeriv_succ, hv.deriv_eq, deriv_const'] at hpos
  exact (lt_irrefl _ hpos)

/-- Pointwise null rotation test. V indexes vertical vectors, p(U) is
<X,U> and p(X)>0. The hypotheses are Bianchi and the two components of
infinitesimal curvature invariance derived in NON_KERR.md. -/
theorem null_rotation_forces_zero {V : Type*} {X : V} {p : V → ℝ}
    {S T : V → V → ℝ} {D : ℝ} (hp : 0 < p X)
    (skew : ∀ U, S X U - S U X = 2 * T X U)
    (first : ∀ U, D * p U - S X U - 2 * T X U = 0)
    (second : ∀ Z U, -2 * p X * T Z U + p Z * S U X - p U * S Z X = 0) :
    ∀ Z U, T Z U = 0 := by
  have hxx : S X X = D * p X := by linarith [first X, skew X]
  have h (U : V) : S U X = D * p U := by
    have aux := second X U
    rw [hxx] at aux
    have hu : S U X = D * p U - 4 * T X U := by linarith [skew U, first U]
    rw [hu] at aux
    have ht : p X * T X U = 0 := by linarith
    rw [hu, (mul_eq_zero.mp ht).resolve_left hp.ne']
    ring
  intro Z U
  have aux := second Z U
  rw [h U, h Z] at aux
  have ht : p X * T Z U = 0 := by linarith
  exact (mul_eq_zero.mp ht).resolve_left hp.ne'

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

/-- Retain the actual flow, twist constant and metric from reconstruction. -/
def Realized (G Q : ℝ → ℝ) : Prop :=
  ∃ (P om R u v : ℝ → ℝ) (k : ℝ), 0 < k ∧
    AxisData (-1) 1 G P (fun x => Q x/G x) om ∧
    InteriorFlow (-1) 1 k (-1) 1 G P Q R u v om ∧
    (∀ x ∈ J, OrbitFlow.energy (-1) 1 k (G x) (P x) (Q x) (R x) (u x) (v x) = 0) ∧
    (∀ x ∈ J, (P x / G x)^2 * deriv om x = k / (G x)^3) ∧
    RegularSphericalData (-1) 1 (horizonData G P (fun x => Q x/G x) om) ∧
    VacuumEquations (-1) (-1) 1 (horizonData G P (fun x => Q x/G x) om)

private theorem reconstruct {G A B Q R W : ℝ → ℝ} (j : Jet G A B Q R W)
    (right : Q 1 = 0) (leftSlope : 0 < derivWithin Q I (-1))
    (rightSlope : derivWithin Q I 1 < 0)
    (g : ∀ x ∈ I, 0.21 < G x ∧ G x < 0.22)
    (a : ∀ x ∈ I, |A x| < 0.000017) (b : ∀ x ∈ I, |B x| < 0.000034)
    (r : ∀ x ∈ I, |R x| < 0.72)
    (p : ∀ x ∈ I, 0.32 < Jet.P G A B Q R x ∧ Jet.P G A B Q R x < 0.35) :
    Realized G Q := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ha : (-1 : ℝ) ∈ I := by norm_num
  let P := Jet.P G A B Q R
  let S := Jet.S G A B Q R W
  let k := Real.sqrt (Jet.K G A B Q R W (-1))
  have pp : ∀ x ∈ I, 0 < P x := fun x hx => lt_trans (by norm_num) (p x hx).1
  have pk : 0 < Jet.K G A B Q R W (-1) := by
    have hl := kBound (g _ ha) (a _ ha) (b _ ha) (r _ ha) (p _ ha)
    simp only [Jet.K, kVal, Jet.S, sVal, j.left, zero_mul, add_zero]
    exact lt_trans (by norm_num) hl
  have hk : 0 < k := Real.sqrt_pos.mpr pk
  have ek (x : ℝ) (hx : x ∈ J) :
      k^2 = kVal (G x) (A x) (B x) (Q x) (R x) (P x) (S x) :=
    (Real.sq_sqrt pk.le).trans (j.conserved hx)
  obtain ⟨om, hom, hrot⟩ := twist_exists (k := k) hab j.cg j.smoothP j.pg pp
  have axes := axisData_of_profile hab j.cg j.smoothP j.cq hom j.pg pp j.pq
    j.left right leftSlope rightSlope hk hrot
  have flow := toFlow j (P := P) (S := S) (fun _ => rfl) (fun _ => rfl)
    j.smoothP.continuousOn j.smoothS.continuousOn pp ek hrot
  refine ⟨P, om, _, _, _, k, hk, axes, flow, fun _ hx => flow.energy_zero hx,
    ?_, horizonData_regular axes, vacuum_of_flow flow⟩
  intro x hx
  have pg := (flow.posG x hx).ne'
  have pos := (flow.posP x hx).ne'
  rw [(flow.dom x hx).deriv, OrbitFlow.T]
  field_simp

/-- The same regular solution has positive twist and a diagnostic which
is nonzero somewhere on *each* nonempty open subinterval. -/
theorem obstructed_solution :
    ∃ G Q : ℝ → ℝ, Realized G Q ∧
      (∀ x ∈ J, 0 < iteratedDeriv 3 G x) ∧
      (∀ a b : ℝ, a < b → Ioo a b ⊆ J →
        ∃ x ∈ Ioo a b, diagnostic (fun t => Q t/G t) G x ≠ 0) := by
  obtain ⟨G, Q, w, T, hc, cg, cq, cw, ql, qr, g, hw⟩ := analytic_existence
  have hi := centered_to_integrals G Q w T hc
  have h := restore_of_integrals G Q w T hi
  have bq := dirichlet_bounds h cq ql qr g
  have ht := restore_t_bound hi g hw (fun x hx => (bq x hx).1)
  have hg (x : ℝ) (hx : x ∈ I) : 0.21 < G x ∧ G x < 0.22 := by
    constructor <;> linarith [abs_le.mp (g x hx)]
  have h0 := bq 0 (by norm_num)
  have hq : |Q 0| ≤ 0.4 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h0.1]
  have hr : |deriv Q 0| ≤ 0.0006 := by
    have he : derivWithin Q I 0 = deriv Q 0 :=
      derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    simpa [he] using h0.2
  have hd := derivativeBounds hi cg hg hw hq hr ht
  have e : Enclosure G Q w := ⟨cg, cq, cw, hg, fun x hx => (hd x hx).1, fun x hx => (hd x hx).2,
    fun x hx => (bq x hx).1, fun x hx => (bq x hx).2⟩

  have j := e.jet h
  obtain ⟨_, qb, sl, sr⟩ := e.endpoints
  have pos (x : ℝ) (hx : x ∈ J) : 0 < iteratedDeriv 3 G x := by
    rw [iteratedDeriv_succ, (h.gThird x hx).deriv]
    have hw0 : 0 < w x := lt_of_lt_of_le (by norm_num) (hw x (Ioo_subset_Icc_self hx)).1
    exact div_pos (mul_pos (h.posG x hx) hw0) (by norm_num)
  refine ⟨G, Q, reconstruct j qb sl sr e.g e.a e.b e.rBound e.pBound, pos, ?_⟩
  intro a b hab sub
  apply local_obstruction hab (fun x hx => div_pos (h.posQ x (sub hx)) (h.posG x (sub hx)))
    _ _ (fun x hx => pos x (sub hx))
  · intro x hx
    have gx := j.dg x (sub hx)
    have gd : DifferentiableAt ℝ (deriv G) x := by
      have eq : deriv G =ᶠ[𝓝 x] derivWithin G I := by
        filter_upwards [isOpen_Ioo.mem_nhds (sub hx)] with y hy
        exact (j.dg y hy).deriv
      exact ((j.da x (sub hx)).congr_of_eventuallyEq eq).differentiableAt
    exact diagnostic_formula ((h.diffQ x (sub hx)).div gx.differentiableAt (h.posG x (sub hx)).ne') gd
  · exact fun x hx => (h.gThird x (sub hx)).continuousAt.continuousWithinAt

#check obstructed_solution
#print axioms diagnostic_formula
#print axioms affine_diagnostic
#print axioms local_obstruction
#print axioms null_rotation_forces_zero
#print axioms obstructed_solution

end PC3461.NonKerr
end
