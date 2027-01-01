import DefDefs

/-! The twisted and straight covers together give four spins at each base vertex.
In the rotated coordinates a twist exchanges the last two coordinates of the
target vertex, while the two fields couple to the first two coordinates. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

variable {V : Type} [Fintype V]

def qSum (i : Fin 4) (σ : V → Quad) : ℝ := ∑ x, 2 * coord i (σ x)

def qEnergy (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) (σ : V → Quad) : ℝ :=
  criticalBeta * ∑ x, ∑ i,
    let u := σ x
    let v := σ (f x i)
    coord 0 u * coord 0 v + coord 1 u * coord 1 v +
      if w x i then coord 2 u * coord 3 v + coord 3 u * coord 2 v
      else coord 2 u * coord 2 v + coord 3 u * coord 3 v

private def qEquiv (V : Type) :
    ((V × Bool → Bool) × (V × Bool → Bool)) ≃ (V → Quad) where
  toFun p x := ((p.1 (x, false), p.1 (x, true)), (p.2 (x, false), p.2 (x, true)))
  invFun σ := (fun x => if x.2 then (σ x.1).1.2 else (σ x.1).1.1,
               fun x => if x.2 then (σ x.1).2.2 else (σ x.1).2.1)
  left_inv := by
    intro p
    apply Prod.ext <;> funext ⟨x, b⟩ <;> cases b <;> rfl
  right_inv := by intro σ; rfl

theorem q_partition [DecidableEq V] (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) (h t : ℝ) :
    bondZ (liftShift f w) (h + t) * bondZ (liftShift f (fun _ _ => false)) (h - t) =
      ∑ σ : V → Quad, Real.exp (qEnergy f w σ + h * qSum 0 σ + t * qSum 1 σ) := by
  unfold bondZ
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (qEquiv V) _ _ fun ⟨σ, τ⟩ => ?_
  rw [← Real.exp_add]
  apply congrArg Real.exp
  rw [add_add_add_comm, add_assoc (qEnergy _ _ _)]
  simp only [Fintype.sum_prod_type, qEnergy, qSum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (γ := Bool), Finset.sum_comm (γ := Bool), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hw : w x i <;> simp [liftShift, qEquiv, coord, hw] <;> ring
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [qEquiv, coord]
    ring

end Ising3D.Per
