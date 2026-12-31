import Magnetization.FourierFiniteDefs

/-! # Summation by parts for real potentials on the torus -/

noncomputable section
namespace Magnetization.Fourier

open Ising3D Finset

variable {L : ℕ} [NeZero L]

/-- The potential drop along each positive coordinate direction. -/
def bondGrad (a : InfraSite L → ℝ) (x : InfraSite L) (i : Fin 3) : ℝ :=
  a x - a (x + infraUnit L i)

omit [NeZero L] in
theorem div_bondGrad (a : InfraSite L → ℝ) (x : InfraSite L) :
    infraDiv (bondGrad a) x = lap a x := by
  refine sum_congr rfl fun i _ => ?_
  simp only [bondGrad, sub_add_cancel]
  ring

/-- Shifting the incoming bond by one step gives the adjoint identity. -/
theorem sum_mul_infraDiv (a : InfraSite L → ℝ) (g : InfraSite L → Fin 3 → ℝ) :
    ∑ x, a x * infraDiv g x = ∑ x, ∑ i, bondGrad a x i * g x i := by
  simp only [infraDiv, mul_sum, mul_sub, bondGrad, sub_mul, sum_sub_distrib]
  congr 1
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (infraUnit L i))
    (fun x => a x * g (x - infraUnit L i) i)]
  refine sum_congr rfl fun x _ => ?_
  change a (x + infraUnit L i) * g (x + infraUnit L i - infraUnit L i) i = _
  rw [add_sub_cancel_right]

/-- With this normalization the Laplacian form counts each bond once. -/
theorem lap_energy (a : InfraSite L → ℝ) :
    ∑ x, a x * lap a x = infraEnergy (bondGrad a) := by
  simp_rw [← div_bondGrad, sum_mul_infraDiv, infraEnergy, sq]

/-- Equivalently the sum runs over unordered nearest-neighbor pairs. -/
theorem lap_energy_edges (h3 : 3 ≤ L) (a : InfraSite L → ℝ) :
    ∑ x, a x * lap a x =
      ∑ e ∈ infraEdges L, infraQuad (fun x y => a x - a y) e := by
  rw [lap_energy, infraEdges_sum L h3]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [infraQuad_mk, bondGrad]
  ring

end Magnetization.Fourier
