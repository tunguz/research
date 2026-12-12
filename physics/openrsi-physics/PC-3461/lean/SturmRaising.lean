import SturmSpectrum

/- Integrate the derivative ladder algebraically. At a nonzero spectral
parameter a particular primitive is forced by the equation. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Sturm

variable {a b β μ : ℝ} {q g : ℝ → ℝ} {k : ℕ} {x : ℝ}

def primitive (a b : ℝ) (q : ℝ → ℝ) (k : ℕ) (μ : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (q x*D a b g x + ((k:ℝ)+1)*D a b q x*g x)/μ

theorem primitive_smooth (v : Quadratic a b β q) (c : ContDiffOn ℝ ∞ g (Icc a b)) :
    ContDiffOn ℝ ∞ (primitive a b q k μ g) (Icc a b) :=
  ((v.smooth.mul (smooth_D v.ord c)).add
    ((contDiffOn_const.mul (smooth_D v.ord v.smooth)).mul c)).div_const _

theorem primitive_d (v : Quadratic a b β q) (h : μ≠0)
    (w : Wave a b q (k+1) (μ+2*β*((k:ℝ)+1)) g) (i : x ∈ Ioo a b) :
    HasDerivAt (primitive a b q k μ g) (g x) x := by
  have ddq : HasDerivAt (D a b q) (-2*β) x := (v.acc x i).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem i).mono fun _ j => D_eq j)
  have j := (diff v.smooth i).fun_mul (diff (smooth_D v.ord w.smooth) i)
  have l := (ddq.const_mul ((k:ℝ)+1)).fun_mul (diff w.smooth i)
  refine ((j.fun_add l).div_const μ).congr_deriv ?_
  rw [div_eq_iff h]
  have e := w.eqn x i
  push_cast at e
  linear_combination e

theorem primitive_eq (v : Quadratic a b β q) (h : μ≠0)
    (w : Wave a b q (k+1) (μ+2*β*((k:ℝ)+1)) g) :
    EqOn (D a b (primitive a b q k μ g)) g (Icc a b) := by
  refine EqOn.of_subset_closure (s:=Ioo a b) ?_
    (smooth_D v.ord (primitive_smooth v w.smooth)).continuousOn w.smooth.continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo v.ord.ne])
  intro t m
  exact (D_eq m).trans (primitive_d v h w m).deriv

theorem primitive_wave (v : Quadratic a b β q) (h : μ≠0)
    (w : Wave a b q (k+1) (μ+2*β*((k:ℝ)+1)) g) :
    Wave a b q k μ (primitive a b q k μ g) := by
  have e := primitive_eq v h w
  refine ⟨primitive_smooth v w.smooth,fun x i => ?_⟩
  have ex := e (Ioo_subset_Icc_self i)
  have d : D a b (D a b (primitive a b q k μ g)) x = D a b g x :=
    derivWithin_congr e ex
  rw [d,ex,primitive,mul_div_cancel₀ _ h]

def RegularMode (a b : ℝ) (q : ℝ → ℝ) (k : ℕ) (μ : ℝ) (n : ℕ) :=
  ∃ f, Wave a b q k μ f ∧ f a≠0 ∧ f b≠0 ∧ (zeros a b f).Finite ∧
    (zeros a b f).ncard=n ∧ ∀ x ∈ Ioo a b, f x=0 → deriv f x≠0

theorem raise (v : Quadratic a b β q) (l : D a b q a≠0) (r : D a b q b≠0)
    {n : ℕ} (h : μ≠0) (m : RegularMode a b q (k+1) (μ+2*β*((k:ℝ)+1)) n) :
    RegularMode a b q k μ (n+1) := by
  obtain ⟨g,w,ga,gb,f,c,d⟩ := m
  let y := primitive a b q k μ g
  have u := primitive_wave v h w
  have t (x : ℝ) (i : x ∈ Ioo a b) : HasDerivAt y (g x) x := primitive_d v h w i
  have fin := (count_derivative u.smooth.continuousOn t f).1
  have z : zeros a b (D a b y) = zeros a b g := by
    ext x
    by_cases i : x ∈ Ioo a b
    · change (x ∈ Ioo a b ∧ D a b y x=0) ↔ (x ∈ Ioo a b ∧ g x=0)
      rw [show D a b y x=g x from primitive_eq v h w (Ioo_subset_Icc_self i)]
    exact iff_of_false (fun j => i j.1) (fun j => i j.1)
  have e : (zeros a b (D a b y)).ncard+1=(zeros a b y).ncard := (u.drop v h fin).2
  rw [z,c] at e
  have pk : (k:ℝ)+1≠0 := by positivity
  refine ⟨y,u,?_,?_,fin,e.symm,?_⟩
  · simp only [y,primitive,v.left,zero_mul,zero_add]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero pk l) ga) h
  · simp only [y,primitive,v.right,zero_mul,zero_add]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero pk r) gb) h
  intro x i p j
  have u₀ : g x=0 := (t _ i).deriv.symm.trans j
  have v₀ : D a b g x≠0 := (D_eq i).trans_ne (d x i u₀)
  simp only [y,primitive,u₀,mul_zero,add_zero] at p
  exact (div_ne_zero (mul_ne_zero (v.pos _ i).ne' v₀) h) p

theorem exact_spectrum (v : Quadratic a b β q) (l : D a b q a≠0) (r : D a b q b≠0)
    (p : 0<β) {n : ℕ} :
    RegularMode a b q k μ n ↔ μ= -β*n*((n:ℝ)+2*k+1) := by
  constructor
  · rintro ⟨f,w,_,_,c,d,_⟩
    exact w.spectrum v c d
  intro e
  induction n generalizing k μ with
  | zero =>
    have m : μ=0 := by simpa using e
    have f : zeros a b (fun _ => 1)=∅ := by simp [zeros]
    refine ⟨fun _ => 1,⟨contDiffOn_const,?_⟩,one_ne_zero,one_ne_zero,
      by rw [f]; exact finite_empty,by rw [f,ncard_empty],fun _ _ z => (one_ne_zero z).elim⟩
    intro x i
    simp [D,m]
  | succ n ih =>
    have nz : μ≠0 := by
      rw [e]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr p.ne') (by positivity)) (by positivity)
    apply raise v l r nz
    apply ih
    push_cast at e ⊢
    linear_combination e

#print axioms primitive_wave
#print axioms raise
#print axioms exact_spectrum
end PC3461.Sturm
end
