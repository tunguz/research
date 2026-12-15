import EvansConnectionDeriv

/-! A definition of the vacuum equation using only components of a
metric as functions, matrix inversion, coordinate differentiation and
finite sums. The two phase directions act trivially on biaxial data. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix Filter Topology Set
noncomputable section
namespace PC3461.Evans.Symbol

abbrev MetricField := ℝ → Domain → Square

def partialAt (k : Idx) (f : ℝ → Domain → ℝ) (τ : ℝ) (p : Domain) :=
  deriv (fun z => f (advance τ k z) (slide p k z)) 0

def Christoffel (g : MetricField) (i j l : Idx) (τ : ℝ) (p : Domain) :=
  ∑ a, Ring.inverse (g τ p) i a *
    ((1/2:ℝ) * (partialAt j (fun t q => g t q a l) τ p +
      partialAt l (fun t q => g t q a j) τ p - partialAt a (fun t q => g t q j l) τ p))

def Ricci (g : MetricField) (i j : Idx) (τ : ℝ) (p : Domain) :=
  ∑ k, (partialAt k (Christoffel g k j i) τ p - partialAt j (Christoffel g k k i) τ p +
    ∑ l, (Christoffel g k k l τ p * Christoffel g l j i τ p -
          Christoffel g k j l τ p * Christoffel g l k i τ p))

def Einstein (g : MetricField) (i j : Idx) (τ : ℝ) (p : Domain) :=
  Ricci g i j τ p + 4 * g τ p i j

abbrev FieldFamily := ℝ → Domain → Response

def pencilAt (F : FieldFamily) (ε : ℝ) : MetricField :=
  fun τ p => (F τ p).pencil ε

def pathAlong (F : FieldFamily) (τ : ℝ) (p : Domain) (ε : ℝ) (k : Idx) (z : ℝ) :=
  (F (advance τ k z) (slide p k z)).path ε

/-- True first and second coordinate derivatives of a metric family on
a patch stable under sufficiently small coordinate translations. -/
structure RegularPath (F : FieldFamily) (A : Domain → Prop) : Prop where
  near : ∀ p, A p → ∀ k, ∀ᶠ z in 𝓝 (0:ℝ), A (slide p k z)
  symm : ∀ τ p ε, ((F τ p).path ε).Symm
  dg : ∀ τ p ε k, A p → ∀ i j,
    HasDerivAt (fun z => (pathAlong F τ p ε k z).g i j) (((F τ p).path ε).d k i j) 0
  ddg : ∀ τ p ε k, A p → ∀ l i j,
    HasDerivAt (fun z => (pathAlong F τ p ε k z).d l i j) (((F τ p).path ε).dd k l i j) 0

section
variable {F : FieldFamily} {A : Domain → Prop} (H : RegularPath F A)
  (τ : ℝ) (p : Domain) (ε : ℝ) (hp : A p)
include H hp

theorem metric_partial (k i j : Idx) :
    partialAt k (fun t q => pencilAt F ε t q i j) τ p =
    ((F τ p).path ε).d k i j :=
  (H.dg τ p ε k hp i j).deriv

theorem coordinate_gamma (i j l : Idx) :
    Christoffel (pencilAt F ε) i j l τ p =
    ((F τ p).path ε).gamma i j l := by
  simp only [Christoffel,metric_partial H τ p ε hp,Tensor.gamma,Tensor.up,add5_real]
  rfl

theorem coordinate_gamma_deriv
    (hu : IsUnit (pencilAt F ε τ p)) (k i j l : Idx) :
    HasDerivAt (fun z => Christoffel (pencilAt F ε) i j l
      (advance τ k z) (slide p k z))
      (((F τ p).path ε).gammaD k i j l) 0 := by
  have hz : pathAlong F τ p ε k 0 = (F τ p).path ε := by
    rw [pathAlong,advance_zero,slide_zero]
  have h := Tensor.gamma_deriv hz hu (fun _ => rfl)
    (H.dg τ p ε k hp) (H.ddg τ p ε k hp) i j l
  apply h.congr_of_eventuallyEq
  filter_upwards [H.near p hp k] with z hmem
  exact coordinate_gamma H _ _ ε hmem i j l

theorem coordinate_equation (hu : IsUnit (pencilAt F ε τ p)) (i j : Idx) :
    Einstein (pencilAt F ε) i j τ p = (F τ p).equation i j ε := by
  rw [Response.equation,Tensor.standard (H.symm τ p ε)]
  have hd (k l i j : Idx) : partialAt k (Christoffel (pencilAt F ε) l i j) τ p =
      ((F τ p).path ε).gammaD k l i j :=
    (coordinate_gamma_deriv H τ p ε hp hu k l i j).deriv
  simp only [Einstein,Ricci,hd,coordinate_gamma H τ p ε hp,Tensor.ric]
  rfl

theorem regular_equation_near (i j : Idx) :
    (fun e => Einstein (pencilAt F e) i j τ p) =ᶠ[𝓝 (0:ℝ)]
      (F τ p).equation i j := by
  filter_upwards [(F τ p).pencil_unit] with e hu
  exact coordinate_equation H τ p e hp hu i j

end

def metricLine (b : Side) (s : Rate) (a : Amplitude) := pencilAt (response b s a)

theorem near_interior {b : Side} {p : Domain} (hp : p.r ∈ radialInterior b) (k : Idx) :
    ∀ᶠ z in 𝓝 (0:ℝ), (slide p k z).r ∈ radialInterior b := by
  have ho : IsOpen (radialInterior b) := by
    cases b
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  exact (slide_r p k).continuousAt.eventually (ho.eventually_mem (by simpa using hp))

theorem regular_side (b : Side) (s : Rate) (a : Amplitude) :
    RegularPath (response b s a) (fun p => p.r ∈ radialInterior b ∧ p.w = w s) where
  near p hp k := by
    filter_upwards [near_interior hp.1 k] with z hz
    exact ⟨hz,(slide_w p k z).trans hp.2⟩
  symm := path_symm b s a
  dg τ p ε k hp := shifted_g b s a τ p ε k hp.1 hp.2
  ddg τ p ε k hp := shifted_d b s a τ p ε k hp.1 hp.2

theorem equation_near (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain)
    (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (i j : Idx) :
    (fun e => Einstein (metricLine b s a e) i j τ p) =ᶠ[𝓝 (0:ℝ)]
      (response b s a τ p).equation i j :=
  regular_equation_near (regular_side b s a) τ p ⟨hp,hw⟩ i j

#print axioms coordinate_gamma_deriv
#print axioms coordinate_equation
#print axioms regular_equation_near
#print axioms equation_near
end PC3461.Evans.Symbol
