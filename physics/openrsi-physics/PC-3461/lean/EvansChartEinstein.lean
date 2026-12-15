import EvansJoinedSmooth

/-! The trace-reversed vacuum equation in ordinary coordinates on ℝ⁵.
The operator below allows coefficients depending on all coordinates.
The identification with the invariant ansatz uses equality in a
neighborhood at each derivative, including derivatives of Christoffels. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Topology
noncomputable section
namespace PC3461.Evans.Symbol

def chartLine (x : Idx → ℝ) (k : Idx) (z : ℝ) : Idx → ℝ :=
  x + z • Pi.single k 1

def chartPartial (k : Idx) (f : (Idx → ℝ) → ℝ) (x : Idx → ℝ) :=
  deriv (fun z => f (chartLine x k z)) 0

def chartChristoffel (g : (Idx → ℝ) → Square) (i j l : Idx) (x : Idx → ℝ) :=
  ∑ a, Ring.inverse (g x) i a *
    ((1/2:ℝ) * (chartPartial j (fun y => g y a l) x +
      chartPartial l (fun y => g y a j) x - chartPartial a (fun y => g y j l) x))

def chartRicci (g : (Idx → ℝ) → Square) (i j : Idx) (x : Idx → ℝ) :=
  ∑ k, (chartPartial k (chartChristoffel g k j i) x -
    chartPartial j (chartChristoffel g k k i) x +
    ∑ l, (chartChristoffel g k k l x * chartChristoffel g l j i x -
          chartChristoffel g k j l x * chartChristoffel g l k i x))

def chartEinstein (g : (Idx → ℝ) → Square) (i j : Idx) (x : Idx → ℝ) :=
  chartRicci g i j x + 4 * g x i j

theorem chartLine_apply (x : Idx → ℝ) (k : Idx) (z : ℝ) (j : Idx) :
    chartLine x k z j = x j + axis j k * z := by
  by_cases h : j = k <;> simp [chartLine,axis,h,Ne.symm]

theorem chartLine_near (k : Idx) {x : Idx → ℝ} (hx : x ∈ chartInterior) :
    ∀ᶠ z in 𝓝 (0:ℝ), chartLine x k z ∈ chartInterior := by
  have h : Continuous (chartLine x k) := by unfold chartLine; fun_prop
  exact h.continuousAt.eventually (chart_open.eventually_mem (by simpa [chartLine] using hx))

private theorem point_eq {p q : Domain} (hr : p.r = q.r) (hm : p.m = q.m)
    (hw : p.w = q.w) : p = q := by
  rcases p with ⟨⟨_,_,_⟩,_,_,_⟩
  rcases q with ⟨⟨_,_,_⟩,_,_,_⟩
  simp_all

theorem chartLine_slide (s : Rate) (k : Idx) {x : Idx → ℝ} (hx : x ∈ chartInterior) :
    ∀ᶠ z in 𝓝 (0:ℝ), chartPoint s (chartLine x k z) = slide (chartPoint s x) k z := by
  filter_upwards [chartLine_near k hx,slide_local (chartPoint s x) k] with z hz h
  obtain ⟨h₁,h₂,h₃⟩ := chartPoint_eq s hx
  obtain ⟨g₁,g₂,g₃⟩ := chartPoint_eq s hz
  apply point_eq
  · rw [h.1,h₁,g₁,chartLine_apply]
  · rw [h.2,h₂,g₂,chartLine_apply]
  · rw [slide_w,h₃,g₃]

theorem chartPartial_eq (s : Rate) (k : Idx) (f : ℝ → Domain → ℝ) {x : Idx → ℝ}
    (hx : x ∈ chartInterior) :
    chartPartial k (fun z => f (z 0) (chartPoint s z)) x =
      partialAt k f (x 0) (chartPoint s x) := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [chartLine_slide s k hx] with z hz
  rw [hz,chartLine_apply,advance]

theorem chartChristoffel_eq (s : Rate) (g : MetricField) (i j l : Idx) {x : Idx → ℝ}
    (hx : x ∈ chartInterior) :
    chartChristoffel (fun z => g (z 0) (chartPoint s z)) i j l x =
      Christoffel g i j l (x 0) (chartPoint s x) := by
  have h (k a b : Idx) := chartPartial_eq s k (fun t p => g t p a b) hx
  simp only [chartChristoffel,Christoffel,h]

theorem chartEinstein_eq (s : Rate) (g : MetricField) (i j : Idx) {x : Idx → ℝ}
    (hx : x ∈ chartInterior) :
    chartEinstein (fun z => g (z 0) (chartPoint s z)) i j x =
      Einstein g i j (x 0) (chartPoint s x) := by
  have hd (k l a b : Idx) :
      chartPartial k (chartChristoffel (fun z => g (z 0) (chartPoint s z)) l a b) x =
        partialAt k (Christoffel g l a b) (x 0) (chartPoint s x) := by
    rw [← chartPartial_eq s k (Christoffel g l a b) hx]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [chartLine_near k hx] with z hz
    exact chartChristoffel_eq s g l a b hz
  simp only [chartEinstein,Einstein,chartRicci,Ricci,hd,chartChristoffel_eq s g _ _ _ hx]

#print axioms chartPartial_eq
#print axioms chartChristoffel_eq
#print axioms chartEinstein_eq
end PC3461.Evans.Symbol
