module

public import IsingI.Wall.Grid
public import NonGaussianQFT.Grid.LimitBox

/-! The zero-field response at the origin in growing free boxes. -/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

/-- Critical free-box correlation with the origin, extended by zero outside the box. -/
def freePair (n : ℕ) (x : Site) : ℝ :=
  if hx : x ∈ box n then
    DSS.correlation (Wall.J (box n)) 0 ⟨0, by simp [box, Fintype.mem_piFinset]⟩ ⟨x, hx⟩
  else 0

theorem freePair_eq_G (n : ℕ) (x : Site) : freePair n x = Grid.G (box n) 0 x := by
  by_cases hx : x ∈ box n
  · rw [freePair, dite_eq_left hx, Wall.correlation_eq]
  · have h0 : (0 : Site) ∈ box n := by simp [box, Fintype.mem_piFinset]
    rw [freePair, dite_eq_right hx, Grid.G, dite_eq_left h0, dite_eq_right hx]

theorem tendsto_freePair (ν : CriticalState) (x : Site) :
    Tendsto (fun n => freePair n x) atTop (𝓝 (spinCorrelation ν x)) := by
  simpa only [freePair_eq_G, sub_zero] using Grid.tendsto_G_box ν 0 x

/-- Keep the summation radius fixed while taking the thermodynamic limit. -/
theorem tendsto_sum_freePair (ν : CriticalState) (R : ℕ) :
    Tendsto (fun n => ∑ x ∈ box R, freePair n x) atTop (𝓝 (boxSusceptibility ν R)) :=
  tendsto_finsetSum (box R) fun x _ => tendsto_freePair ν x

end IsingI.Magnetic
end
