import PositiveNecessity
import PositiveUnique

/- Regular filling for strict parameters, uniqueness, and a local
congruence lemma for the single-spin endpoint extension. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Positive
open PositiveProfiles

variable {Λ m a c s t : ℝ} {d e : OrbitData}
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

/-- The same oriented profile determines the full metric in a real
angular basis up to one constant shear and one choice of sign. -/
theorem unique_gram (rd : RegularSphericalData (-1) 1 d)
    (re : RegularSphericalData (-1) 1 e) (p : Profile Λ m a c d) (q : Profile Λ m a c e) :
    ∃ σ τ : ℝ, σ^2 = 1 ∧ ∀ x ∈ I,
      e.gamma x = d.gamma x ∧ e.g11 x = d.g11 x ∧
      e.g12 x = σ*d.g12 x + τ*d.g11 x ∧
      e.g22 x = d.g22 x + 2*σ*τ*d.g12 x + τ^2*d.g11 x := by
  have hg : EqOn e.gamma d.gamma I := fun _ hx => (q.warp hx).trans (p.warp hx).symm
  have hp : EqOn e.g11 d.g11 I := by
    intro x hx
    apply mul_left_cancel₀ (re.gamma_positive x hx).ne'
    rw [q.angular x hx, hg hx, p.angular x hx]
  have hd : EqOn e.determinant d.determinant I := by
    intro x hx
    apply mul_left_cancel₀ (re.gamma_positive x hx).ne'
    rw [q.radial x hx, hg hx, p.radial x hx]
  obtain ⟨k,hk,sk,_⟩ := p.rotation
  obtain ⟨l,hl,sl,_⟩ := q.rotation
  obtain ⟨σ,τ,hσ,_,hu⟩ := PositiveUnique.gram rd re hg hp hd hk hl (sl.trans sk.symm)
  exact ⟨σ,τ,hσ,fun x hx => ⟨hg hx,hp hx,hu x hx⟩⟩

/-- VacuumEquations is local on the open interval. In particular changing
the value of the lower diagonal entry at an axis has no effect. -/
theorem transfer (v : VacuumEquations Λ (-1) 1 d) (hg : e.gamma = d.gamma)
    (hp : e.g11 = d.g11) (hy : e.g12 = d.g12) (hz : EqOn e.g22 d.g22 J) :
    VacuumEquations Λ (-1) 1 e := by
  have hD : EqOn e.determinant d.determinant J := by
    intro x hx
    simp only [OrbitData.determinant,hp,hy,hz hx]
  have hh : EqOn e.gram d.gram J := by
    intro x hx
    simp only [OrbitData.gram,hp,hy,hz hx]
  have hi : EqOn e.gramInverse d.gramInverse J := by
    intro x hx
    simp only [OrbitData.gramInverse,hp,hy,hz hx,hD hx]
  have hd : EqOn e.gramDerivative d.gramDerivative J := by
    intro x hx
    ext i j
    have eq : (fun y => e.gram y i j) =ᶠ[𝓝 x] (fun y => d.gram y i j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy' using by rw [hh hy']
    exact eq.deriv_eq
  have hr : e.hRadial = d.hRadial := by unfold OrbitData.hRadial; rw [hg]
  constructor
  · intro x hx
    have eq : e.determinant =ᶠ[𝓝 x] d.determinant := (isOpen_Ioo.eventually_mem hx).mono hD
    unfold OrbitData.ricciRadial
    rw [hD hx, hi hx, hd hx, eq.iteratedDeriv_eq 2, eq.deriv_eq, hr]
    exact v.radial x hx
  · intro x hx i j
    have eq : (fun y => e.determinant y * e.gramDerivative y i j) =ᶠ[𝓝 x]
        (fun y => d.determinant y * d.gramDerivative y i j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy' using by rw [hD hy',hd hy']
    unfold OrbitData.ricciAngular OrbitData.hAngular
    rw [eq.deriv_eq, hD hx, hi hx, hd hx, hh hx, hr, hg]
    exact v.angular x hx i j

/-- The two-spin branch has P positive on the closed interval.
All choices of normalized parameters in the strict range occur. -/
theorem strict_axes (hl : 0 < Λ) (hs : 0 ≤ s) (hs1 : s < 1)
    (ht : Λ*s < t+Λ) :
    ∃ (om : ℝ → ℝ) (k : ℝ),
      k^2 = 8*(1-s^2)*(t+2*Λ)*((t+Λ)^2-Λ^2*s^2) ∧
      (∀ x ∈ J, HasDerivAt om (k/((1+s*x)*(angular Λ t 1 s x)^2)) x) ∧
      RegularSphericalData (-1) 1 (horizonData (fun x => 1+s*x) (angular Λ t 1 s)
        (fun x => (1-x^2)*(t+3*Λ+Λ*s*x)/(1+s*x)) om) := by
  have hns := lt_of_le_of_lt (mul_nonneg hl.le hs) ht
  have hma : |s| < 1 := by rwa [abs_of_nonneg hs]
  have hn : 0 < t+Λ*1 := by simpa
  have hb : Λ*|s| < t+Λ*1 := by simpa [abs_of_nonneg hs]
  obtain ⟨pg, pq, pp, la, lb⟩ := admissible hl hma hn hb.le
  have p (x : ℝ) (hx : x ∈ I) : 0 < angular Λ t 1 s x := by
    by_cases e : x = -1 ∨ x = 1
    · obtain ⟨_, he, hiff, _⟩ := axis hl hma hn hb.le e
      exact he.lt_of_ne (fun hz => hb.ne (hiff.mp hz.symm).1)
    · exact pp x ⟨lt_of_le_of_ne hx.1 (fun hh => e (.inl hh.symm)),
        lt_of_le_of_ne hx.2 (fun hh => e (.inr hh))⟩
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ => 1+s*x) I := by fun_prop
  have hp : ContDiffOn ℝ ∞ (angular Λ t 1 s) I := by
    unfold angular
    exact ContDiffOn.div (by fun_prop) hg (fun x hx => (pg x hx).ne')
  let Q := fun x : ℝ => (1-x^2)*(t+3*Λ+Λ*s*x)
  have hq : ContDiffOn ℝ ∞ Q I := by unfold Q; fun_prop
  have hab : (-1 : ℝ) < 1 := by norm_num
  let K := 8*(1-s^2)*(t+2*Λ)*((t+Λ)^2-Λ^2*s^2)
  have hK : 0 < K := by
    have h1 : 0 < 1-s^2 := by nlinarith
    have h2 : 0 < t+2*Λ := by linarith
    have h3 : 0 < (t+Λ)^2-Λ^2*s^2 := by
      rw [← mul_pow]
      nlinarith [mul_nonneg hl.le hs]
    unfold K
    positivity
  obtain ⟨om, ho, hr⟩ := twist_exists (k := Real.sqrt K) hab hg hp pg p
  have hq₁ : 0 < derivWithin Q I (-1) := by
    have hs₁ : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
    rw [((hs₁.differentiable (by simp) (-1)).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab (-1) (by norm_num)))]
    simpa [Q] using la
  have hq₂ : derivWithin Q I 1 < 0 := by
    have hs₂ : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
    rw [((hs₂.differentiable (by simp) 1).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab 1 (by norm_num)))]
    simpa [Q] using lb
  exact ⟨om, Real.sqrt K, Real.sq_sqrt hK.le, hr, horizonData_regular
    (axisData_of_profile hab hg hp hq ho pg p (by simpa [Q] using pq)
      (by norm_num [Q]) (by norm_num [Q]) hq₁ hq₂ (Real.sqrt_pos.mpr hK) hr)⟩

#print axioms unique_gram
#print axioms transfer
#print axioms strict_axes
end PC3461.Positive
end
