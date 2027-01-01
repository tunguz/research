import PerLiftDef

/-!
# Oriented-bond sums and relabeling the torus

The three positive steps are counted with their full multiplicities, including
when a small side length causes endpoints to coincide.
-/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

def forward (n : ℕ) (x : T n) (i : Fin 3) : T n := x + Pi.single i 1

theorem Z_eq_bondZ (n : ℕ) [NeZero n] (h : ℝ) :
    Z n h = bondZ (forward n) h := by
  unfold Z part bondZ
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · exact congrArg (@Finset.univ (T n → Bool)) (Subsingleton.elim _ _)
  unfold mass hamiltonian
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [J, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', forward]

theorem bondZ_congr {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (f : V → Fin 3 → V) (g : W → Fin 3 → W)
    (he : ∀ x i, e (f x i) = g (e x) i) (h : ℝ) :
    bondZ f h = bondZ g h := by
  unfold bondZ
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun σ => ?_
  congr 1
  refine congrArg₂ (· + ·) (Fintype.sum_equiv e _ _ ?_) (Fintype.sum_equiv e _ _ ?_)
  · intro x
    simp [← he]
  · intro x
    simp

end Ising3D.Per
