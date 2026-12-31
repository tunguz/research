import Magnetization.Weights

/-!
# Single-site decomposition for complex activities

A configuration is the set of minus spins. Pinning one site to plus
contributes a factor to the activity at each remaining site. Pinning it
to minus instead leaves the coefficient of its own activity.
-/

open scoped ComplexConjugate

noncomputable section
namespace Magnetization

variable {V : Type*} [DecidableEq V]

/-- Unnormalized expectation, including the partition sum when `f = 1`. -/
def configSum (J : V → V → ℝ) (s : Finset V) (z : V → ℂ) (f : Finset V → ℂ) : ℂ :=
  ∑ t ∈ s.powerset, (cutWeight J s t : ℂ) * (∏ i ∈ t, z i) * f t

def spinAt (o : V) (t : Finset V) : ℂ := if o ∈ t then -1 else 1

/-- The coefficient of `z v` in the sum on `insert v s`, for `v ∉ s`. -/
def minusSum (J : V → V → ℝ) (s : Finset V) (v : V) (z : V → ℂ) (f : Finset V → ℂ) : ℂ :=
  ∑ t ∈ s.powerset, (cutWeight J (insert v s) (insert v t) : ℂ) *
    (∏ i ∈ t, z i) * f (insert v t)

@[simp] theorem conj_spinAt (o : V) (t : Finset V) : conj (spinAt o t) = spinAt o t := by
  unfold spinAt
  split <;> simp

variable (J : V → V → ℝ)

theorem configSum_insert {s : Finset V} {v : V} (hv : v ∉ s) (z : V → ℂ) (f : Finset V → ℂ) :
    configSum J (insert v s) z f =
      configSum J s (fun i ↦ z i * (J i v : ℂ)) f + z v * minusSum J s v z f := by
  unfold configSum minusSum
  rw [Finset.sum_powerset_insert hv, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [cutWeight_pin hv (Finset.mem_powerset.mp ht), Complex.ofReal_mul,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
    ring
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hvt : v ∉ t := fun h ↦ hv (Finset.mem_powerset.mp ht h)
    rw [Finset.prod_insert hvt]
    ring

theorem configSum_congr {s : Finset V} {z z' : V → ℂ} (hz : ∀ i ∈ s, z i = z' i)
    (f : Finset V → ℂ) : configSum J s z f = configSum J s z' f := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.prod_congr (rfl : t = t) (fun i hi ↦ hz i (Finset.mem_powerset.mp ht hi))]

theorem minusSum_congr {s : Finset V} (v : V) {z z' : V → ℂ} (hz : ∀ i ∈ s, z i = z' i)
    (f : Finset V → ℂ) : minusSum J s v z f = minusSum J s v z' f := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.prod_congr (rfl : t = t) (fun i hi ↦ hz i (Finset.mem_powerset.mp ht hi))]

theorem configSum_spin_outside {s : Finset V} {o : V} (ho : o ∉ s) (z : V → ℂ) :
    configSum J s z (spinAt o) = configSum J s z (fun _ ↦ 1) := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hot : o ∉ t := fun h ↦ ho (Finset.mem_powerset.mp ht h)
  simp only [spinAt, hot, ↓reduceIte]

theorem minusSum_spin_self (s : Finset V) (v : V) (z : V → ℂ) :
    minusSum J s v z (spinAt v) = -minusSum J s v z (fun _ ↦ 1) := by
  simp [minusSum, spinAt, Finset.sum_neg_distrib]

theorem configSum_real (s : Finset V) {z : V → ℂ} {f : Finset V → ℂ}
    (hz : ∀ i ∈ s, conj (z i) = z i) (hf : ∀ t, conj (f t) = f t) :
    conj (configSum J s z f) = configSum J s z f := by
  rw [configSum, map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, map_prod, hf,
    Finset.prod_congr (rfl : t = t) (fun i hi ↦ hz i (Finset.mem_powerset.mp ht hi))]

theorem minusSum_real (s : Finset V) (v : V) {z : V → ℂ} {f : Finset V → ℂ}
    (hz : ∀ i ∈ s, conj (z i) = z i) (hf : ∀ t, conj (f t) = f t) :
    conj (minusSum J s v z f) = minusSum J s v z f := by
  rw [minusSum, map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [map_mul, map_mul, Complex.conj_ofReal, map_prod, hf,
    Finset.prod_congr (rfl : t = t) (fun i hi ↦ hz i (Finset.mem_powerset.mp ht hi))]

end Magnetization
