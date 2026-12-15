import EvansRealGenerator
import EvansExteriorVerified

/-! Exclude ordinary C¹ vector fields on each real coordinate collar.
The two angle variables carry the physical lattice. Components are in
the log-radial basis, with their radial argument t = y/(y+7/5). -/
open Set Matrix
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

def hopfPeriodic (d : ℝ) (f : RealChart → ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ ψ φ u v : ℝ, ∀ n m : ℤ,
    u + v/2 = n*(2*Real.pi) → u - v/2 = m*(2*Real.pi) →
      f (phasePoint t τ μ (ψ+u,φ+v)) = f (phasePoint t τ μ (ψ,φ))

theorem physical_periodic {d : ℝ} {f : RealChart → ℝ} (h : hopfPeriodic d f) :
    periodicOn d f := by
  intro t ht τ μ hm a b he
  change cover a = cover b at he
  have hk : cover (a-b) = 0 := by
    apply add_right_cancel (b := cover b)
    rw [← cover_add,sub_add_cancel,zero_add,he]
  obtain ⟨n,m,hn,hm'⟩ := (hopf_periods _ _).mp hk
  have hp := h t ht τ μ hm b.1 b.2 (a.1-b.1) (a.2-b.2) n m hn hm'
  simpa using hp

def realGrad (f : RealChart → ℝ) (x : RealChart) (i : Idx) :=
  (if i = 4 then x 4*(1-x 4) else 1) * (fderiv ℝ f x) (direction i)

def realLie (X : Idx → RealChart → ℝ) (x : RealChart) (i j : Idx) :=
  x 4*(1-x 4)*deriv (fun z => logMetric z (x 2) i j) (x 4)*X 4 x +
    deriv (fun z => logMetric (x 4) z i j) (x 2)*X 2 x +
    ∑ k, (logMetric (x 4) (x 2) k j * realGrad (X k) x i +
      logMetric (x 4) (x 2) i k * realGrad (X k) x j)

def realizesMetric (d : ℝ) (s : Rate) (H : MetricField) (X : Idx → RealChart → ℝ) :=
  ∀ t ∈ Ioo (0:ℝ) d, ∀ ht : t ∈ Ioo (0:ℝ) 1, ∀ τ, ∀ μ (hm : μ ∈ Ioo (-1:ℝ) 1),
    ∀ ψ φ i j, let p := compactPoint s ht hm
      realLie X (phasePoint t τ μ (ψ,φ)) i j = toLog p.r (H τ p) i j

variable {d : ℝ} {X : Idx → RealChart → ℝ}
    (hf : ∀ k, ContDiffOn ℝ 1 (X k) (realPatch d)) (hp : ∀ k, periodicOn d (X k))
include hf hp

theorem grad_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) d) (τ : ℝ) {μ : ℝ}
    (hm : μ ∈ Ioo (-1:ℝ) 1) (a : ℝ × ℝ) (k i : Idx) :
    (realGenerator hf hp).grad t τ μ (cover a) k i =
      realGrad (X k) (phasePoint t τ μ a) i := by
  induction i using Fin.lastCases with
  | last =>
    change (realGenerator hf hp).grad _ _ _ _ _ 4 = realGrad _ _ 4
    rw [Generator.grad_r,realGrad,ite_eq_left rfl]
    exact congrArg (fun y => t*(1-t)*y) (grad_cover (hf k) (hp k) _ ht hm a)
  | cast i =>
    have hi : i.castSucc ≠ (4:Idx) := by fin_cases i <;> decide
    rw [Generator.grad_tangent,realGrad,ite_eq_right hi,one_mul]
    exact grad_cover (hf k) (hp k) _ ht hm a

theorem coordinate_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) d) (τ : ℝ) {μ : ℝ}
    (hm : μ ∈ Ioo (-1:ℝ) 1) (a : ℝ × ℝ) (i j : Idx) :
    (realGenerator hf hp).coordinateLie t τ μ (cover a) i j =
      realLie X (phasePoint t τ μ a) i j := by
  have hv (k : Idx) : ((realGenerator hf hp).X k).val t τ μ (cover a) =
      X k (phasePoint t τ μ a) := profile_cover (hf k).continuousOn (hp k) ht hm a
  simp only [Generator.coordinateLie,hv,grad_eq hf hp ht τ hm,realLie]
  rfl

omit hf hp in
theorem exterior_no_real {s : Rate} {H : MetricField} (h : ExteriorMode s H)
    (hd : d ∈ Ioc (0:ℝ) 1) (hc : ∀ k, ContDiffOn ℝ 1 (X k) (realPatch d))
    (hP : ∀ k, hopfPeriodic d (X k)) : ¬ realizesMetric d s H X := by
  intro he
  have hq k := physical_periodic (hP k)
  apply h.no_generator d hd (realGenerator hc hq)
  rw [Generator.generates_iff_angles]
  intro t ht ht' τ μ hm ψ φ i j
  exact (coordinate_eq hc hq ht τ hm (ψ,φ) i j).trans (he t ht ht' τ μ hm ψ φ i j)

#print axioms physical_periodic
#print axioms coordinate_eq
#print axioms exterior_no_real
end PC3461.Evans.Geometry
