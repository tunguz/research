import EvansInstability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp

/- Exclude gauge jets using transport in the compact coordinate t=y/x.
Z(t) gives the ten value components Q/t for solutions from a junction jet.
No spectral or initial-boundary-value existence theorem is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Topology Set Matrix
noncomputable section
namespace PC3461.Evans
open Junction

def lapseRatio (t : ℝ) := 1 + (19/7)*(1-t)
def fibre (t : ℝ) := 1 + (19/5)*(1-t)^2
def timeCoeff (t : ℝ) := lapseRatio t / ((19/14)*fibre t)
def radialCoeff (t : ℝ) :=
  (2-fibre t) * Real.sqrt (lapseRatio t / lapseRatio (5/12))

/-- The gauge equations in triangular order. The first coefficient uses
N U = constant. With U = 0 the tangential generators are independent of u.
All derivatives and terms involving unconstrained generators have been
eliminated from each equation by the preceding vanishing conditions. -/
structure Transport (u : ℝ) where
  eval : ℝ → Jet → Fin 10 → ℝ
  zero : ∀ t, eval t 0 = 0
  radial : ∀ t ∈ Ioo (0:ℝ) 1, ∀ g : Amplitude,
    eval t (gauge u *ᵥ g) 4 = radialCoeff t * g 0
  shear : ∀ t ∈ Ioo (0:ℝ) 1, ∀ g : Amplitude, g 0 = 0 →
    t * eval t (gauge u *ᵥ g) 8 = g 3 / 2 ∧ t * eval t (gauge u *ᵥ g) 9 = g 4 / 2
  time : ∀ t ∈ Ioo (0:ℝ) 1, ∀ g : Amplitude, g 0 = 0 → g 3 = 0 →
    eval t (gauge u *ᵥ g) 2 = -timeCoeff t * g 1
  hopf : ∀ t ∈ Ioo (0:ℝ) 1, ∀ g : Amplitude, g 0 = 0 → g 1 = 0 → g 4 = 0 →
    t * eval t (gauge u *ᵥ g) 5 = fibre t * g 2

variable {u : ℝ} {F : Filter ℝ} {e : ℝ}

private theorem fibre_pos (t : ℝ) : 0 < fibre t := by
  unfold fibre
  positivity

private theorem radial_ne (he : e = 0 ∨ e = 1) : radialCoeff e ≠ 0 := by
  apply mul_ne_zero
  · rcases he with rfl | rfl <;> norm_num [fibre]
  · apply (Real.sqrt_pos.2 _).ne'
    rcases he with rfl | rfl <;> norm_num [lapseRatio]

private theorem time_pos (he : e = 0 ∨ e = 1) : 0 < timeCoeff e := by
  exact div_pos (by rcases he with rfl | rfl <;> norm_num [lapseRatio])
    (mul_pos (by norm_num) (fibre_pos _))

theorem Transport.gauge_decay [F.NeBot] (T : Transport u)
    (he : e = 0 ∨ e = 1) (ht : Tendsto (fun t => t) F (𝓝 e))
    (hi : ∀ᶠ t in F, t ∈ Ioo (0:ℝ) 1) (g : Amplitude)
    (h : ∀ i, Tendsto (fun t => T.eval t (gauge u *ᵥ g) i) F (𝓝 0)) : g = 0 := by
  have hb : Continuous fibre := by unfold fibre; fun_prop
  have hr : Continuous radialCoeff := by unfold radialCoeff lapseRatio fibre; fun_prop
  have hc : Continuous timeCoeff := by
    unfold timeCoeff
    exact (show Continuous lapseRatio by unfold lapseRatio; fun_prop).div
      (continuous_const.mul hb) (fun t => (mul_pos (by norm_num) (fibre_pos t)).ne')
  have hmul (i : Fin 10) : Tendsto (fun t => t * T.eval t (gauge u *ᵥ g) i) F (𝓝 0) := by
    simpa using ht.mul (h i)
  have g0 : g 0 = 0 := by
    have hlim := (h 4).congr' (hi.mono fun t h' => T.radial t h' g)
    have hz := tendsto_nhds_unique ((hr.continuousAt.tendsto.comp ht).mul_const (g 0)) hlim
    exact (mul_eq_zero.mp hz).resolve_left (radial_ne he)
  have g3 : g 3 = 0 := by
    have hlim := (hmul 8).congr' (hi.mono fun t h' => (T.shear t h' g g0).1)
    have hz : g 3 / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  have g4 : g 4 = 0 := by
    have hlim := (hmul 9).congr' (hi.mono fun t h' => (T.shear t h' g g0).2)
    have hz : g 4 / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  have g1 : g 1 = 0 := by
    have hlim := (h 2).congr' (hi.mono fun t h' => T.time t h' g g0 g3)
    have hz := tendsto_nhds_unique ((hc.continuousAt.tendsto.comp ht).neg.mul_const (g 1)) hlim
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (time_pos he).ne')
  have g2 : g 2 = 0 := by
    have hlim := (hmul 5).congr' (hi.mono fun t h' => T.hopf t h' g g0 g1 g4)
    have hz := tendsto_nhds_unique ((hb.continuousAt.tendsto.comp ht).mul_const (g 2)) hlim
    exact (mul_eq_zero.mp hz).resolve_left (fibre_pos e).ne'
  funext i
  fin_cases i <;> assumption

/-- End data expressed as normalized amplitudes. Dividing the response Q/t
by its scalar envelope has a finite limit. The leading coefficients encode
all five input amplitudes. -/
def Leading (T : Transport u) (Z : Plane) (F : Filter ℝ) (env : ℝ → ℝ)
    (seed : Amplitude → Fin 10 → ℝ) : Prop :=
  ∀ a i, Tendsto (fun t => T.eval t (Z *ᵥ a) i / env t) F (𝓝 (seed a i))

theorem Transport.physical [F.NeBot] (T : Transport u)
    (he : e = 0 ∨ e = 1) (ht : Tendsto (fun t => t) F (𝓝 e))
    (hi : ∀ᶠ t in F, t ∈ Ioo (0:ℝ) 1)
    {Z : Plane} {env : ℝ → ℝ} {seed : Amplitude → Fin 10 → ℝ}
    (hn : Tendsto env F (𝓝 0)) (hne : ∀ᶠ t in F, env t ≠ 0)
    (hs : ∀ a, seed a = 0 → a = 0) (h : Leading T Z F env seed) :
    Physical u Z := by
  intro a g hj
  have hx : Z *ᵥ a = gauge u *ᵥ (-g) := by
    rw [mulVec_neg]
    exact eq_neg_of_add_eq_zero_left hj
  have hg : -g = 0 := by
    apply T.gauge_decay he ht hi
    intro i
    rw [← hx]
    have hlim := (h a i).mul hn
    rw [mul_zero] at hlim
    exact hlim.congr' (hne.mono fun t h' => div_mul_cancel₀ _ h')
  rw [hg,mulVec_zero] at hx
  apply hs
  funext i
  have hlim := h a i
  simp only [hx,T.zero,Pi.zero_apply,zero_div] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

#print axioms Transport.gauge_decay
#print axioms Transport.physical
end PC3461.Evans
