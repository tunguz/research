import Comparison

/- Negative Lambda, normalized to Lambda = -1 and c = 1.
   The section r = -N is transverse and crossed at most once.
   One scalar equation identifies the two components of the velocity. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeMatching

def H₁ (G P : ℝ) : ℝ := -2 + 2*G + P/G
def H₂ (G P K : ℝ) : ℝ := 2*G - P/G + K/(G*P^2)
def shell (D r f b : ℝ) : ℝ := r*(2*f+b) - f^2 - f*b - b^2 - D

/-- The scalar matching equation for a solution coming from each axis,
both parameterized in their respective inward directions. -/
theorem opposite_iff {D N f b f' b' : ℝ} (hN : 3 ≤ N)
    (left : shell D (-N) f b = 0) (right : shell D N f' b' = 0)
    (hf : |f| < 1) (hb : |b| < 1) (hf' : |f'| < 1) (hb' : |b'| < 1) :
    (b-f)+(b'-f') = 0 ↔ f = -f' ∧ b = -b' := by
  constructor
  · intro matchEq
    have pos : 0 < 2*N + f + b - f' - b' := by
      linarith only [hN, (abs_lt.mp hf).1, (abs_lt.mp hb).1, (abs_lt.mp hf').2, (abs_lt.mp hb').2]
    have aux : (f+f')*(2*N + f + b - f' - b') = 0 := by
      have he : b' = f+f'-b := by linarith
      rw [he] at right ⊢
      unfold shell at left right
      linear_combination (-2/3)*left + (2/3)*right
    have eq := (mul_eq_zero.mp aux).resolve_right pos.ne'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- The scaled energy is the original constrained orbit energy,
including sign reversal of q for the opposite orientation. -/
theorem scaled_energy {G P k Q R u v q : ℝ} (hq : q ≠ 0) (he : Q = q^2) :
    shell (2*H₁ G P+H₂ G P (k^2)) (R/q) (q*u) (q*v) =
      OrbitFlow.energy (-1) 1 k G P Q R u v := by
  rw [he]
  unfold shell H₁ H₂ OrbitFlow.energy
  rw [show R/q * (2*(q*u)+q*v) = R*(2*u+v) by field_simp]
  ring

variable {a b k : ℝ} {G P Q R u v om : ℝ → ℝ}

theorem shell_of_flow (h : InteriorFlow (-1) 1 k a b G P Q R u v om)
    {x q : ℝ} (hx : x ∈ Ioo a b) (he : Q x = q^2) :
    shell (2*H₁ (G x) (P x)+H₂ (G x) (P x) (k^2)) (R x/q) (q*u x) (q*v x) = 0 := by
  have hn : q ≠ 0 := fun hz => (h.posQ x hx).ne' (by rw [he, hz]; norm_num)
  rw [scaled_energy hn he]
  exact h.energy_zero hx

/-- Change from volume coordinate x to s with dx/ds=q=sqrt(Q).
The statement checks the normalized evolution of q, r, f and b. -/
theorem rescale (h : InteriorFlow (-1) 1 k a b G P Q R u v om)
    {s : ℝ} {x : ℝ → ℝ} (hx : x s ∈ Ioo a b)
    (hd : HasDerivAt x (Real.sqrt (Q (x s))) s) :
    let q := fun t => Real.sqrt (Q (x t))
    let r := fun t => R (x t) / q t
    let f := fun t => q t * u (x t)
    let w := fun t => q t * v (x t)
    HasDerivAt q (r s*q s/2) s ∧
    HasDerivAt r (-2+6*G (x s)-(r s)^2/2) s ∧
    HasDerivAt f (H₁ (G (x s)) (P (x s))-r s*f s/2) s ∧
    HasDerivAt w (H₂ (G (x s)) (P (x s)) (k^2)-r s*w s/2) s ∧
    HasDerivAt (fun t => Real.log (G (x t))) (f s) s ∧
    HasDerivAt (fun t => Real.log (P (x t))) (w s) s := by
  intro q r f w
  have pq := h.posQ _ hx
  have sq : q s ^ 2 = Q (x s) := Real.sq_sqrt pq.le
  have q0 : q s ≠ 0 := (Real.sqrt_pos.mpr pq).ne'
  change HasDerivAt x (q s) s at hd
  have dq : HasDerivAt q (r s*q s/2) s := by
    refine (((h.dQ _ hx).comp s hd).sqrt pq.ne').congr_deriv ?_
    change R (x s) * q s / (2 * q s) = _
    unfold r
    field_simp
  refine ⟨dq, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((h.dR _ hx).comp s hd).fun_div dq q0).congr_deriv ?_
    dsimp only [Function.comp_apply, r]
    field_simp
    ring
  · refine (dq.fun_mul ((h.du _ hx).comp s hd)).congr_deriv ?_
    dsimp only [Function.comp_apply, OrbitFlow.U, H₁, f, r]
    rw [← sq]
    field_simp
    ring
  · refine (dq.fun_mul ((h.dv _ hx).comp s hd)).congr_deriv ?_
    have p0 := (h.posP _ hx).ne'
    have g0 := (h.posG _ hx).ne'
    dsimp only [Function.comp_apply, OrbitFlow.V, H₂, w, r]
    rw [← sq]
    field_simp
    ring
  · have g0 := (h.posG _ hx).ne'
    refine (((h.dG _ hx).comp s hd).log g0).congr_deriv ?_
    dsimp only [Function.comp_apply, f]
    field_simp
  · have p0 := (h.posP _ hx).ne'
    refine (((h.dP _ hx).comp s hd).log p0).congr_deriv ?_
    dsimp only [Function.comp_apply, w]
    field_simp

/-- For t=1/r the apparent singularity is absorbed by differentiating
t*z. This identity is valid component by component, with z=f or z=b. -/
theorem reciprocal_chart {s C H : ℝ} {r z : ℝ → ℝ} (hr : r s ≠ 0)
    (dr : HasDerivAt r (C-(r s)^2/2) s)
    (dz : HasDerivAt z (H-r s*z s/2) s) :
    let t := fun x => (r x)⁻¹
    HasDerivAt t ((1-2*C*(t s)^2)/2) s ∧
    HasDerivAt (fun x => t x*z x) ((2*t s*H-2*C*(t s)^2*z s)/2) s := by
  intro t
  have dt : HasDerivAt t ((1-2*C*(t s)^2)/2) s := by
    refine (dr.inv hr).congr_deriv ?_
    unfold t
    field_simp
    ring
  refine ⟨dt,(dt.fun_mul dz).congr_deriv ?_⟩
  unfold t
  field_simp
  ring

/-- A global integrating factor removes any need to assume r is
monotone between the ends. The crossing has strictly negative slope. -/
theorem crossing {N : ℝ} {r : ℝ → ℝ} (hN : 3 ≤ N) (hab : a < b)
    (hc : ContinuousOn r (Icc a b)) (hg : ∀ x ∈ Ioo a b, G x < 1)
    (dr : ∀ x ∈ Ioo a b, HasDerivAt r (-2+6*G x-(r x)^2/2) x)
    (ha : -N < r a) (hb : r b < -N) :
    (∃! x, x ∈ Ioo a b ∧ r x = -N) ∧
    (∀ x ∈ Ioo a b, r x = -N → deriv r x < -(1/2)) := by
  let U := fun x => Real.exp (-N*x) * (r x+N)
  have dec : StrictAntiOn U (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · exact (show ContinuousOn (fun x => Real.exp (-N*x)) (Icc a b) by fun_prop).mul
        (hc.add continuousOn_const)
    rw [interior_Icc]
    intro x hx
    have h : HasDerivAt U (Real.exp (-N*x)*(-2+6*G x-(r x+N)^2/2-N^2/2)) x := by
      refine ((((hasDerivAt_id' x).const_mul (-N)).exp).fun_mul
        ((dr x hx).add_const N)).congr_deriv ?_
      ring
    rw [h.deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith [hg x hx, sq_nonneg (r x+N)])
  constructor
  · obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' hab.le hc (show -N ∈ Ioo (r b) (r a) from ⟨hb,ha⟩)
    refine ⟨x,⟨hx,ex⟩,?_⟩
    rintro y ⟨hy,ey⟩
    exact dec.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx) (by simp [U, ey, ex])
  · intro x hx he
    rw [(dr x hx).deriv, he]
    nlinarith [hg x hx]

#print axioms opposite_iff
#print axioms scaled_energy
#print axioms shell_of_flow
#print axioms rescale
#print axioms reciprocal_chart
#print axioms crossing

end PC3461.NegativeMatching
end
