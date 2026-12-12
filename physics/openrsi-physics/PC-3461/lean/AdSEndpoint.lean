import AdSVolterra
import AdSOrbit

/- General axis construction in the volume coordinate. The fourth
component keeps the parameter K constant as the other three evolve. -/
open Metric Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSEndpoint
open AdSDisk AdSOrbit

abbrev State := E × ℂ

def initial (g p κ K : ℝ) : State := (((g:ℂ),(p:ℂ),(κ:ℂ)),(K:ℂ))

def S (x : State) : State :=
  ((x.1.2.2, x.1.2.1/x.1.1-2+2*x.1.1, x.2/(x.1.1*x.1.2.1^2)-x.1.2.1/x.1.1+2*x.1.1), 0)

def D (x : State × State) : State := (field (x.1.1,x.2.1),0)

private theorem rs (u : State) (h : star u = u) : star (S u) = S u := by
  have a : star u.1.1 = u.1.1 := congrArg (fun v => v.1.1) h
  have b : star u.1.2.1 = u.1.2.1 := congrArg (fun v => v.1.2.1) h
  have c : star u.1.2.2 = u.1.2.2 := congrArg (fun v => v.1.2.2) h
  have k : star u.2 = u.2 := congrArg Prod.snd h
  simp [S,Prod.star_def,star_div₀,star_mul',a,b,c,k] at *

private theorem rd (u v : State) (hu : star u = u) (hv : star v = v) :
    star (D (u,v)) = D (u,v) := by
  have a : star u.1.1 = u.1.1 := congrArg (fun t => t.1.1) hu
  have b : star u.1.2.1 = u.1.2.1 := congrArg (fun t => t.1.2.1) hu
  have c : star v.1.1 = v.1.1 := congrArg (fun t => t.1.1) hv
  have d : star v.1.2.1 = v.1.2.1 := congrArg (fun t => t.1.2.1) hv
  have e : star v.1.2.2 = v.1.2.2 := congrArg (fun t => t.1.2.2) hv
  simp [D,field,Prod.star_def,star_div₀,star_mul',a,b,c,d,e] at *

variable {g p κ K : ℝ}

theorem regular_sources (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    ContDiffAt ℂ 1 S (initial g p κ K) ∧
    ContDiffAt ℂ 1 D (initial g p κ K,S (initial g p κ K)) := by
  have ng : (g:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have np : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have nk : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  constructor
  · unfold S
    fun_prop (disch := simp [initial,ng,np])
  · unfold D field
    fun_prop (disch := simp [initial,S,nk])

theorem uniform (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ ∀ g' p' κ' K' : ℝ,
      dist (initial g' p' κ' K') (initial g p κ K) ≤ b/2 →
      ∃ U V : ℂ → State, InBox (initial g p κ K) b r U ∧ Regular r V ∧
        U 0 = initial g' p' κ' K' ∧ V 0 = S (U 0) ∧
        (∀ z ∈ ball (0:ℂ) r, HasDerivAt U (D (U z,V z)) z) ∧
        (∀ z ∈ ball (0:ℂ) r, HasDerivAt (fun w => w • V w) (S (U z)) z) ∧
        ∀ n : ℕ, ∀ z ∈ closedBall (0:ℂ) r,
          dist ((update (AdSVolterra.rhs S D) (initial g' p' κ' K'))^[n]
            (fun _ => initial g' p' κ' K') z) (U z) ≤ 2*b*(1/2)^n := by
  obtain ⟨s,d⟩ := regular_sources hg hp hk K
  obtain ⟨b,r,hb,hr,solutions⟩ := AdSVolterra.family s d rs rd
  refine ⟨b,r,hb,hr,?_⟩
  intro g' p' κ' K' near
  exact solutions _ near (by simp [initial,Prod.star_def])

/-- Real analytic solutions through a singular axis for arbitrary positive
warp, angular length squared, inward slope and arbitrary twist parameter. -/
theorem existence (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    ∃ G P Q, Germ g p κ K G P Q := by
  obtain ⟨b,r,hb,hr,fam⟩ := uniform hg hp hk K
  obtain ⟨U,V,hu,hv,u0,v0,du,dv,_⟩ := fam g p κ K (by rw [dist_self]; positivity)
  let π : State →L[ℂ] E := ContinuousLinearMap.fst _ _ _
  let π' : State →L[ℂ] ℂ := ContinuousLinearMap.snd _ _ _
  have dk (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HasDerivAt (π' ∘ U) 0 z :=
    π'.hasFDerivAt.comp_hasDerivAt _ (du z hz)
  have const (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : (U z).2 = K := by
    have eq := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0:ℂ) r).isPreconnected
      (f := π' ∘ U) (fun t ht => (dk t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (dk t ht).deriv) hz (mem_ball_self hr)
    change (U z).2 = (U 0).2 at eq
    rw [eq,u0]
    rfl
  refine realize g p κ K hg hp hk hr (U := π ∘ U) (V := π ∘ V)
    (congrArg Prod.fst u0) ?_ ?_ ?_ ?_ ?_ (π.differentiable.comp_differentiableOn hv.diff)
  · simp only [Function.comp_apply,v0,u0]
    rfl
  · intro z hz
    exact π.hasFDerivAt.comp_hasDerivAt _ (du z hz)
  · intro z hz
    have eq : π (S (U z)) = source K ((π ∘ U) z) := by
      change (S (U z)).1 = source K (U z).1
      simp [S,source,const z hz]
    exact (π.hasFDerivAt.comp_hasDerivAt _ (dv z hz)).congr_deriv eq
  · exact fun x hx => congrArg Prod.fst (hu.real x (ball_subset_closedBall hx))
  · exact fun x hx => congrArg Prod.fst (hv.real x (ball_subset_closedBall hx))

#print axioms regular_sources
#print axioms uniform
#print axioms existence
end PC3461.AdSEndpoint
end
