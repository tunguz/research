import Turns.PrecisionUniform
import Turns.PrecisionProject
import Turns.CycleTraceKernel
import Turns.PrecisionDecay

/-!
# Adic projection of the actual rooted word index

The derivative is taken before summation. Every word is over the integers
after removing its block entries and its slow straight power. In particular,
division by the trace length is absent. The coefficientwise Taylor identity
can be supplied in iterated form. All regroupings are justified by the
geometric bound and finiteness of every total-degree slice.
-/

noncomputable section
namespace Turns.Precision

open Leading Leading.TraceWord Filter Topology
open scoped LaurentPolynomial PowerSeries

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {x : Parameters F}

theorem project_trace {ι : Type*} {w : ι → TraceIndex} {L : ℕ → F}
    (g : ι → ℤ[T;T⁻¹]) (hx : x.Small)
    (hw : Tendsto (fun i => (w i).degree + (w i).len) cofinite atTop)
    (hs : ∀ j, HasSum (fun i => ((PowerSeries.coeff j (Decay.expand (g i)) : ℤ) : F) *
      (w i).traceProduct x) (L j))
    (hd : Tendsto L atTop (𝓝 0))
    (k : ℕ) (hk : 0 < k) :
    HasSum (fun i => ((g i).coeff (-(k:ℤ)) : F) * (w i).traceProduct x) 0 := by
  let f (i : ι) := liftWord (g i) ((w i).traceProduct x)
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ a : ℤ, ‖(f i).coeff a‖ < ε :=
    fun ε hε => (uniform_both hx hw g ε hε).mono fun _ h => h.1
  have hs' (n : ℕ) :
      HasSum (fun i => PowerSeries.coeff n (Decay.expand (f i))) (L n) := by
    simpa only [f, coeff_expand_liftWord] using hs n
  simpa only [f, coeff_liftWord] using project_zero hu hs' hd (by omega : -(k:ℤ) < 0)

variable [CompleteSpace F]

theorem project_words {L : ℕ → F} (g : Index → ℤ[T;T⁻¹]) (hx : x.Small)
    (hs : ∀ j, HasSum (fun n => ∑ w : Rooted n, ∑' d : Fin 3 → ℕ,
      ((PowerSeries.coeff j (Decay.expand (g ⟨n,w,d⟩)) : ℤ) : F) *
        (index ⟨n,w,d⟩).traceProduct x) (L j))
    (hd : Tendsto L atTop (𝓝 0))
    (k : ℕ) (hk : 0 < k) :
    HasSum (fun i => ((g i).coeff (-(k:ℤ)) : F) * (index i).traceProduct x) 0 := by
  apply project_trace g hx degree_proper _ hd k hk
  intro j
  exact (sum_words hx (fun i => PowerSeries.coeff j (Decay.expand (g i))) (L j)).mpr (hs j)

/-- The coefficient of t^(2j) of a single projected word of length n + 1,
including all three independently chosen slow degrees. -/
def wordCoeff (x : Parameters F) (j n : ℕ) (w : Rooted n) : F :=
  ∑' d : Fin 3 → ℕ, ((PowerSeries.coeff j (Decay.expand (kernel ⟨n,w,d⟩)) : ℤ) : F) *
    (index ⟨n,w,d⟩).traceProduct x

def pointedCoeff (x : Parameters F) (j n : ℕ) : F :=
  ∑ w : Rooted n, wordCoeff x j n w

/-- All projected equations follow from the rooted t∂t Taylor identity
and the scaling of an actual pressure match. -/
theorem project_pressure [CharZero F] {s μ : F} (hx : x.Small) (hs : ‖s‖ < 1)
    {T : Walk.Blocks F} (hm : Walk.Matches Pressure.coeff μ T)
    (ht : ∀ j, HasSum (pointedCoeff x j) (2 * PowerSeries.coeff j
      (PowerSeries.X * d⁄dX (phi (Walk.mapBlocks (s * ·) T)))))
    (k : ℕ) (hk : 0 < k) :
    HasSum (fun i => ((kernel i).coeff (-(k:ℤ)) : F) * (index i).traceProduct x) 0 := by
  simp only [phi_derivative hm] at ht
  exact project_words kernel hx ht (double_decay hs μ) k hk

end Turns.Precision

