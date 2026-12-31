import Turns.ReversalMixedWeighted

/-! # Recurrence after weighting the two auxiliary indices

Each multiplication by the moving linear denominator shifts either auxiliary
degree by at most one. Reindex the two summable tails by the corresponding
injections, retaining every index on the coordinate axes.
-/
noncomputable section
namespace Turns.ReversalMixed.QPower

def applyF {K : Type*} [CommRing K] (c M : K) (f : ℕ → ℕ → ℕ → K) (j k n : ℕ) :=
  f j k (n+1) - c * f j k n +
    (if j = 0 then 0 else M^2 * f (j-1) k n - c * f (j-1) k (n+1)) +
    (if k = 0 then 0 else f j (k-1) n)

variable {K : Type*} [NormedField K] {r l : K} {f : ℕ → ℕ → ℕ → K} {S : ℕ → K}

private theorem shift_first {u : K} {g : ℕ → ℕ → K}
    (h : HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*g i.1 i.2) u) :
    HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*
      (if i.1 = 0 then 0 else g (i.1-1) i.2)) (r*u) := by
  have hinj : Function.Injective (fun i : ℕ × ℕ => (i.1+1,i.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  apply (hinj.hasSum_iff ?_).mp
  · apply (h.mul_left r).congr_fun
    rintro ⟨a,b⟩
    simp only [Function.comp_apply,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ]
    ring
  · rintro ⟨_|a,b⟩ h
    · simp
    · exact (h ⟨(a,b),rfl⟩).elim

private theorem shift_second {u : K} {g : ℕ → ℕ → K}
    (h : HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*g i.1 i.2) u) :
    HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*
      (if i.2 = 0 then 0 else g i.1 (i.2-1))) (l*u) := by
  have hinj : Function.Injective (fun i : ℕ × ℕ => (i.1,i.2+1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  apply (hinj.hasSum_iff ?_).mp
  · apply (h.mul_left l).congr_fun
    rintro ⟨a,b⟩
    simp only [Function.comp_apply,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ]
    ring
  · rintro ⟨a,_|b⟩ h
    · simp
    · exact (h ⟨(a,b),rfl⟩).elim

theorem weighted_apply (c M : K)
    (h : ∀ n, HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*f i.1 i.2 n) (S n)) (n : ℕ) :
    HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*applyF c M f i.1 i.2 n)
      ((1-c*r)*S (n+1)-(c-r*M^2-l)*S n) := by
  have h₁ := (h (n+1)).sub ((h n).mul_left c)
  have h₂ : HasSum (fun i : ℕ × ℕ => (r^i.1*l^i.2)*(M^2*f i.1 i.2 n-c*f i.1 i.2 (n+1)))
      (M^2*S n-c*S (n+1)) := by
    exact (((h n).mul_left (M^2)).sub ((h (n+1)).mul_left c)).congr_fun (fun i => by ring)
  have h₃ := shift_first (g := fun j k => M^2*f j k n-c*f j k (n+1)) h₂
  have h₄ := shift_second (g := fun j k => f j k n) (h n)
  rw [show (1-c*r)*S (n+1)-(c-r*M^2-l)*S n =
    (S (n+1) - c*S n) + r*(M^2*S n-c*S (n+1)) + l*S n by ring]
  apply ((h₁.add h₃).add h₄).congr_fun
  intro i
  unfold applyF
  ring

theorem weighted_recurrence (c M r l : K) (f : ℕ → ℕ → ℕ → K)
    (h : ∀ n, Summable fun i : ℕ × ℕ => (r^i.1*l^i.2)*f i.1 i.2 n)
    (hz : ∀ j k n, applyF c M (applyF c M f) j k n = 0) (n : ℕ) :
    let a := 1-c*r
    let d := c-r*M^2-l
    let S := fun n => ∑' i : ℕ × ℕ, (r^i.1*l^i.2)*f i.1 i.2 n
    a^2*S (n+2) - 2*a*d*S (n+1) + d^2*S n = 0 := by
  intro a d S
  have h₁ := weighted_apply c M (f := f) (r := r) (l := l) (S := S)
    (fun m => (h m).hasSum)
  have h₂ := weighted_apply c M (f := applyF c M f) (r := r) (l := l)
    (S := fun m => a*S (m+1)-d*S m) h₁ n
  have h₃ : a*(a*S (n+2)-d*S (n+1))-d*(a*S (n+1)-d*S n) = 0 :=
    h₂.unique (hasSum_zero.congr_fun (by intros; rw [hz,mul_zero]))
  linear_combination h₃

end Turns.ReversalMixed.QPower
