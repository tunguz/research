import Turns.ReversalFirstAlgebra
import Turns.ReversalFirstVisits
import Turns.CycleTraceKernel
import Turns.PrecisionUniform
import Turns.PrecisionProject
import Turns.PrecisionDecay

/-!
# All-order projection at the uniform first pole

Differentiate in t before taking the constant term. The 3 cyclic axis
choices and the trace length cancel in this pointed expansion. Each
Laurent coefficient is then integral, and a single estimate holds across
all possible words, degrees of δ and pole orders. The Taylor expansion of
the derivative in the rooted words is kept as an explicit hypothesis.
-/

noncomputable section
namespace Turns.ReversalFirst

open Filter Topology CyclicAlgebra Leading.TraceWord
open scoped LaurentPolynomial

variable {F : Type*} [NormedField F] {x : Parameters F}

theorem block_small (hx : x.Small) (i j : Axis ⊕ Axis) : ‖x.block i j‖ < 1 := by
  cases i <;> cases j <;> simp [Parameters.block, D_apply]
  all_goals split_ifs <;> first | exact hx.alpha | exact hx.gamma | exact hx.xi | exact hx.eta | exact hx.u₁ | exact hx.u₂ | exact hx.u₃ | exact hx.u₄

theorem geometric (hx : x.Small) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ w : Leading.TraceIndex, ‖traceProduct w x‖ ≤ q ^ (w.degree + w.len) := by
  let A := Axis ⊕ Axis
  let r (ij : A × A) := ‖x.block ij.1 ij.2‖
  let b := Finset.univ.sup' Finset.univ_nonempty r
  have hb : b < 1 := (Finset.sup'_lt_iff _).mpr fun ij _ => block_small hx ij.1 ij.2
  let q := max ‖x.δ‖ b
  have hδ : ‖x.δ‖ ≤ q := le_max_left _ _
  have h : ∀ i j, ‖x.block i j‖ ≤ q := fun i j =>
    (Finset.le_sup' r (Finset.mem_univ (i,j))).trans (le_max_right _ _)
  refine ⟨q, (norm_nonneg _).trans hδ, max_lt hx.delta hb, fun w => ?_⟩
  rw [traceProduct, norm_mul, norm_prod, norm_pow, pow_add]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hδ _) _ (by positivity)
    (pow_nonneg ((norm_nonneg _).trans hδ) _)
  calc
    _ ≤ ∏ _i : Fin w.len, q :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)
    _ = _ := by simp

def lifted (x : Parameters F) (i : Index) : F[T;T⁻¹] :=
  Precision.liftWord (kernel i) (traceProduct (index i) x)

def residue (x : Parameters F) (k : ℕ) (i : Index) : F :=
  ((kernel i).coeff (-((k+1:ℕ):ℤ)) : F) * traceProduct (index i) x

/-- The Taylor series identity needed from a rooted trace expansion,
at positive degrees only. Degree zero can be supplied arbitrarily. -/
def RootedExpansion (x : Parameters F) (A B C : Walk.Mat F) : Prop :=
  ∃ c : F, ∀ n : ℕ, HasSum
    (fun i : Index => ((PowerSeries.coeff n (Decay.expand (kernel i)) : ℤ) : F) *
      traceProduct (index i) x)
    (if n = 0 then c else Walk.moment (Walk.rule A C (fun _ _ => B)) (2*n) / 3)

variable [IsUltrametricDist F]

theorem uniform_precision (hx : x.Small) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : Index in cofinite, ∀ j : ℤ, ‖(lifted x i).coeff j‖ < ε := by
  obtain ⟨q,h0,hq,h⟩ := geometric hx
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).comp Precision.degree_proper
  filter_upwards [ht.eventually_lt_const hε] with i hi j
  rw [lifted, Precision.coeff_liftWord, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one F _)).trans_lt
    ((h _).trans_lt hi)

