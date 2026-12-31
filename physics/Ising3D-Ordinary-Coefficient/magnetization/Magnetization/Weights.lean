import Ising.Shared.Foundations.Prelude

/-! Cut weights for the finite-volume pinning argument. Each unoriented cut
edge is represented by the ordered pair pointing out of the negative set. -/

noncomputable section
namespace Magnetization

variable {V : Type*} [DecidableEq V]

def cutWeight (J : V → V → ℝ) (s t : Finset V) : ℝ :=
  ∏ i ∈ t, ∏ j ∈ s \ t, J i j

variable {J : V → V → ℝ}

theorem cutWeight_pos (hJ : ∀ i j, 0 < J i j ∧ J i j < 1) (s t : Finset V) :
    0 < cutWeight J s t :=
  Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (hJ i j).1

theorem cutWeight_flip (hJs : ∀ i j, J i j = J j i) {s t : Finset V} (ht : t ⊆ s) :
    cutWeight J s (s \ t) = cutWeight J s t := by
  have h : s \ (s \ t) = t := by
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨fun hx ↦ by tauto, fun hx ↦ ⟨ht hx, fun hn ↦ hn.2 hx⟩⟩
  rw [cutWeight, h, Finset.prod_comm, cutWeight]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hJs j i

theorem cutWeight_pin {s t : Finset V} {v : V} (hv : v ∉ s) (ht : t ⊆ s) :
    cutWeight J (insert v s) t = cutWeight J s t * ∏ i ∈ t, J i v := by
  have hvt : v ∉ t := fun h ↦ hv (ht h)
  have hvs : v ∉ s \ t := fun h ↦ hv (Finset.mem_sdiff.mp h).1
  have h : insert v s \ t = insert v (s \ t) := by
    ext x
    by_cases hx : x = v
    · simp [hx, hvt]
    · simp [hx]
  rw [cutWeight, cutWeight, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.prod_insert hvs, mul_comm]

end Magnetization
