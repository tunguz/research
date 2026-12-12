import SturmRolle

/- Scalar derivative ladder for the regular Jacobi equation on a
finite interval with a positive quadratic coefficient between two roots. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Sturm

def D (a b : ℝ) (f : ℝ → ℝ) := derivWithin f (Icc a b)

structure Quadratic (a b β : ℝ) (q : ℝ → ℝ) : Prop where
  ord : a<b
  smooth : ContDiffOn ℝ ∞ q (Icc a b)
  pos : ∀ x ∈ Ioo a b, 0<q x
  left : q a=0
  right : q b=0
  acc : ∀ x ∈ Ioo a b, HasDerivAt (deriv q) (-2*β) x

structure Wave (a b : ℝ) (q : ℝ → ℝ) (k : ℕ) (μ : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Icc a b)
  eqn : ∀ x ∈ Ioo a b,
    q x*D a b (D a b f) x + ((k:ℝ)+1)*D a b q x*D a b f x=μ*f x

def flux (a b : ℝ) (q : ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  q x^(k+1)*D a b f x
def rhs (q : ℝ → ℝ) (k : ℕ) (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) := μ*q x^k*f x

variable {a b β μ : ℝ} {q f : ℝ → ℝ} {k : ℕ} {x : ℝ}

theorem smooth_D (ab : a<b) (s : ContDiffOn ℝ ∞ f (Icc a b)) :
    ContDiffOn ℝ ∞ (D a b f) (Icc a b) :=
  (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc ab)).mp s |>.2

theorem diff (s : ContDiffOn ℝ ∞ f (Icc a b)) (i : x ∈ Ioo a b) :
    HasDerivAt f (D a b f x) x :=
  (s.differentiableOn (by simp) _ (Ioo_subset_Icc_self i)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds i.1 i.2)

theorem D_eq (i : x ∈ Ioo a b) : D a b f x=deriv f x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds i.1 i.2)

theorem Wave.next (w : Wave a b q k μ f) (v : Quadratic a b β q) :
    Wave a b q (k+1) (μ+2*β*((k:ℝ)+1)) (D a b f) := by
  have s := smooth_D v.ord w.smooth
  refine ⟨s,?_⟩
  intro x i
  have dq := diff v.smooth i
  have du := diff s i
  have ddu := diff (smooth_D v.ord s) i
  have ddq : HasDerivAt (D a b q) (-2*β) x := (v.acc x i).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem i).mono fun _ j => D_eq j)
  have l := (dq.fun_mul ddu).fun_add ((ddq.const_mul ((k:ℝ)+1)).fun_mul du)
  have e := l.unique (((diff w.smooth i).const_mul μ).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem i).mono fun _ j => w.eqn _ j))
  push_cast
  linear_combination e

theorem flux_eq (v : Quadratic a b β q) (s : ContDiffOn ℝ ∞ f (Icc a b)) :
    Wave a b q k μ f ↔
    ∀ x ∈ Ioo a b, HasDerivAt (flux a b q k f) (rhs q k μ f x) x := by
  have l (x : ℝ) (i : x ∈ Ioo a b) := ((diff v.smooth i).fun_pow (k+1)).fun_mul
    (diff (smooth_D v.ord s) i)
  constructor
  · intro w x i
    apply (l x i).congr_deriv
    unfold rhs
    push_cast
    rw [pow_succ]
    linear_combination (q x)^k*w.eqn x i
  intro w
  refine ⟨s,fun x i => ?_⟩
  have e := (l x i).unique (w x i)
  unfold rhs at e
  push_cast at e
  rw [pow_succ] at e
  apply mul_left_cancel₀ (pow_ne_zero k (v.pos _ i).ne')
  linear_combination e

theorem of_flux (v : Quadratic a b β q) (s : ContDiffOn ℝ ∞ f (Icc a b))
    (e : ∀ x ∈ Ioo a b, HasDerivAt (fun y => q y^(k+1)*deriv f y) (μ*q x^k*f x) x) :
    Wave a b q k μ f := by
  apply (flux_eq v s).mpr
  intro x i
  apply (e x i).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds i] with y j
  exact congrArg (q y^(k+1)*·) (D_eq j)

#print axioms Wave.next
#print axioms flux_eq
#print axioms of_flux
end PC3461.Sturm
end
