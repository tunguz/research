import EvansFiveCoordinates
import EvansBoundaryLimit
import EvansPolarChange

/-! Unconditional existence on the open coordinate domain of a growing,
nonzero solution to the linearized Einstein equations on the explicit Kerr
background. The normalizable representative near infinity differs by a
Lie derivative. No assertion about a single gauge at both ends is needed. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans
open Symbol

def chartMode (s : Rate) (a b g : Amplitude) :=
  chartLift s (joinedField s a b g)

variable {s : Rate} {a b g : Amplitude}

theorem GrowingField.solves (h : GrowingField s a b g) :
    solvesEinstein (chartMode s a b g) :=
  (solves_iff s _).mpr h.vacuum

theorem GrowingField.grows (h : GrowingField s a b g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Domain, p.r < δ ∧ p.m = 1/2 ∧ ∃ i j : Idx, i ≠ 0 ∧ j ≠ 0 ∧
      chartMode s a b g (atPoint 0 p) i j ≠ 0 ∧
      (∀ T : ℝ, chartMode s a b g (atPoint (Kerr.ω * T) p) i j =
        Real.exp (s.val * T) * chartMode s a b g (atPoint 0 p) i j) ∧
      Tendsto (fun T => |chartMode s a b g (atPoint (Kerr.ω * T) p) i j|) atTop atTop := by
  obtain ⟨p,hr,hm,hw,i,j,hi,hj,hn⟩ := h.nonzero δ hδ
  have he (τ : ℝ) : chartMode s a b g (atPoint τ p) = joinedField s a b g τ p := by
    rw [chartMode,chartLift,atPoint_eq s τ p hw]
    rfl
  have hg (T : ℝ) : chartMode s a b g (atPoint (Kerr.ω * T) p) =
      Real.exp (s.val * T) • joinedField s a b g 0 p := (he _).trans (h.growth T p)
  refine ⟨p,hr,hm,i.castSucc,j.castSucc,?_,?_,?_,?_,?_⟩
  · exact fun hx => hi (Fin.castSucc_injective 4 hx)
  · exact fun hx => hj (Fin.castSucc_injective 4 hx)
  · rwa [he]
  · intro T
    rw [hg,he,Matrix.smul_apply,smul_eq_mul]
  · have hs : 0 < s.val := bracket.1.trans h.in_bracket.1
    have ht : Tendsto (fun T : ℝ => s.val * T) atTop atTop :=
      tendsto_id.const_mul_atTop hs
    simp only [hg,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (Real.tendsto_exp_atTop.comp ht).atTop_mul_const (abs_pos.mpr hn)

theorem GrowingField.axes (h : GrowingField s a b g) {σ : ℝ} (hσ : σ^2 = 1)
    (v : Polar.Coord) :
    ContDiffOn ℝ ∞ (fun x => Polar.diskField (w s) (radialProfile s a b g) σ x v)
      Polar.disk :=
  Polar.axis_smooth hσ _ h.profile_smooth v

theorem GrowingField.punctured (h : GrowingField s a b g) {σ : ℝ} (hσ : σ^2 = 1)
    {x : Polar.Coord} (hx : x ∈ Polar.disk) (hr : 0 < Polar.radius x) (v : Polar.Coord) :
    let p := Polar.point hσ hx hr (w s) (by linarith [(Arb.w_bounds s).1])
    Polar.diskField (w s) (radialProfile s a b g) σ x v =
      Polar.angular σ x v ⬝ᵥ
        (Polar.spatial (joinedField s a b g (x 0) p) *ᵥ Polar.angular σ x v) := by
  have hw := bracket.1.trans h.in_bracket.1
  rw [joined_harmonic]
  exact Polar.axis_agrees hσ hx hr _ (div_pos hw Kerr.ω_pos) _ _

/-- In the asymptotic chart use the outer representative with the sign
fixed by the full matching equation. -/
def outerMode (s : Rate) (b : Amplitude) : MetricField :=
  fun τ p => -(response .outer s b τ p).field

theorem outer_vacuum (s : Rate) (b : Amplitude) (τ : ℝ) (p : Domain)
    (hw : p.w = w s) (hy : 1 < p.r) : kerrEquation (outerMode s b) τ p := by
  rw [kerr_equation_iff]
  intro i j
  have he := field_equation .outer s b τ p hy hw i j
  have hd : HasDerivAt (fun ε => Einstein (metricLine .outer s b ε) i j τ p)
      0 ((fun ε : ℝ => -ε) 0) := by simpa using he.2
  have h := hd.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hf (ε : ℝ) : (fun t q => background q + ε • outerMode s b t q) =
      metricLine .outer s b (-ε) := by
    funext t q
    simp only [outerMode,smul_neg,metricLine,pencilAt,Symbol.Response.pencil,neg_smul]
    rfl
  simp only [hf,neg_zero]
  refine ⟨he.1,?_⟩
  simpa using! h

theorem outer_limit {α : Type*} {F : Filter α} {p : α → Domain} {μ : ℝ}
    (hr : Tendsto (fun x => (p x).r) F atTop) (hm : ∀ x, (p x).m = μ)
    (s : Rate) (b : Amplitude) (τ : ℝ) (i j : Idx) :
    Tendsto (fun x => outerMode s b τ (p x) i j / ((p x).r+7/5)) F (𝓝 0) := by
  simpa only [outerMode,Matrix.neg_apply,neg_div,neg_zero] using!
    (outer_field_limit hr hm s b τ i j).neg

/-- The two statements have the same witnesses. The rate interval,
junction equations, both representatives, smoothness and coordinate
gauge exclusion are specified in GrowingField. -/
theorem verified_einstein :
    ∃ (s : Rate) (a b g : Amplitude), s.val ∈ Ioo lo hi ∧ 0 < s.val ∧
      354584 / 1000 < 1 / s.val ∧ 1 / s.val < 354585 / 1000 ∧
      GrowingField s a b g ∧ solvesEinstein (chartMode s a b g) ∧
      ∃ x ∈ chartInterior, chartMode s a b g x ≠ 0 := by
  obtain ⟨s,a,b,g,h⟩ := verified_field
  obtain ⟨ht,hu,_⟩ := time_scale h.in_bracket
  obtain ⟨p,_,_,i,j,_,_,hn,_⟩ := h.grows zero_lt_one
  refine ⟨s,a,b,g,h.in_bracket,bracket.1.trans h.in_bracket.1,ht,hu,h,h.solves,
    atPoint 0 p,atPoint_mem _ _,?_⟩
  intro hz
  exact hn (by rw [hz]; rfl)

#print axioms GrowingField.solves
#print axioms GrowingField.grows
#print axioms GrowingField.axes
#print axioms GrowingField.punctured
#print axioms outer_vacuum
#print axioms outer_limit
#print axioms verified_einstein
end PC3461.Evans
