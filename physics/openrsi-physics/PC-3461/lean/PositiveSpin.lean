import PositiveTwist

/- Determine the conserved twist square at the midpoint of the interval.
   The calculation permits zero twist and all signs of the base curvature. -/
open Filter Topology Set BiaxialHorizon
set_option autoImplicit false
noncomputable section

namespace PC3461.PositiveSpin

set_option maxHeartbeats 2000000 in
theorem value {Λ c m a k : ℝ} {d : OrbitData}
    (reg : RegularSphericalData (-1) 1 d)
    (aff : EqOn d.gamma (fun x => m + a*x) (Icc (-1) 1))
    (q : ∀ x ∈ Icc (-1 : ℝ) 1, d.gamma x * d.determinant x = (1-x^2)*(c + 3*Λ*m + Λ*a*x))
    (p : ∀ x ∈ Icc (-1 : ℝ) 1, d.gamma x * d.g11 x =
      c*(d.gamma x)^2 + (c + 2*Λ*m)*(m^2-a^2))
    (hk : ∀ x ∈ Ioo (-1 : ℝ) 1, PositiveTwist.twist d x = k)
    (he : ∀ x ∈ Ioo (-1 : ℝ) 1,
      deriv d.g11 x * deriv d.g22 x - (deriv d.g12 x)^2 =
        (d.determinant x * (2*d.gamma x*deriv (deriv d.gamma) x - (deriv d.gamma x)^2) -
          d.g11 x)/(d.gamma x)^2 - 2*Λ) :
    k^2 = 8*m*(m^2-a^2)*(c+2*Λ*m)*((c+Λ*m)^2-Λ^2*a^2) := by
  have hj : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hi := Ioo_subset_Icc_self hj
  have nh := Icc_mem_nhds hj.1 hj.2
  have hg : d.gamma 0 = m := by simpa using aff hi
  have hpos := (reg.gamma_positive 0 hi).ne'
  have hm : m ≠ 0 := hg ▸ hpos
  have gl : d.gamma =ᶠ[𝓝 0] (fun x => m+a*x) := eventually_of_mem nh (fun _ hx => aff hx)
  have hl : deriv (fun x : ℝ => m+a*x) = (fun _ => a) := by
    funext x
    rw [deriv_const_add, deriv_const_mul_id]
  have dg : deriv d.gamma 0 = a := by rw [gl.deriv_eq, hl]
  have ddg : deriv (deriv d.gamma) 0 = 0 := by
    rw [gl.deriv.deriv_eq, hl, deriv_const']
  have gAt : HasDerivAt d.gamma a 0 :=
    ((reg.smooth_gamma.contDiffAt nh).differentiableAt (by simp)).hasDerivAt.congr_deriv dg
  have D0 : d.determinant 0 = (c+3*Λ*m)/m := by
    rw [eq_div_iff hm, mul_comm, ← hg]
    simpa [hg] using q 0 hi
  have P0 : d.g11 0 = (c*m^2+(c+2*Λ*m)*(m^2-a^2))/m := by
    rw [eq_div_iff hm, mul_comm, ← hg]
    simpa [hg] using p 0 hi
  have dD : deriv d.determinant 0 = -(a*(c+2*Λ*m))/m^2 := by
    have hnum : HasDerivAt (fun x : ℝ => (1-x^2)*(c+3*Λ*m+Λ*a*x)) (Λ*a) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_sub 1).fun_mul
        (((hasDerivAt_id' (0 : ℝ)).const_mul (Λ*a)).const_add (c+3*Λ*m)) using 1
      norm_num
    have hlocal : d.determinant =ᶠ[𝓝 0]
        (fun x => (1-x^2)*(c+3*Λ*m+Λ*a*x)/d.gamma x) := by
      filter_upwards [nh] with y hy
      rw [eq_div_iff (reg.gamma_positive y hy).ne', mul_comm, q y hy]
    rw [((hnum.fun_div gAt hpos).congr_of_eventuallyEq hlocal).deriv, hg]
    ring
  have dP : deriv d.g11 0 = a*(2*c - d.g11 0/m) := by
    have hnum := ((gAt.fun_pow 2).const_mul c).add_const ((c+2*Λ*m)*(m^2-a^2))
    have hlocal : d.g11 =ᶠ[𝓝 0]
        (fun x => (c*d.gamma x^2+(c+2*Λ*m)*(m^2-a^2))/d.gamma x) := by
      filter_upwards [nh] with y hy
      rw [eq_div_iff (reg.gamma_positive y hy).ne', mul_comm, p y hy]
    rw [((hnum.fun_div gAt hpos).congr_of_eventuallyEq hlocal).deriv, hg, P0]
    field_simp
    ring
  rw [← hk 0 hj, PositiveTwist.twist_sq reg hj, he 0 hj, hg, dg, ddg, dD, dP, D0, P0]
  field_simp
  ring

#print axioms value
end PC3461.PositiveSpin
end
