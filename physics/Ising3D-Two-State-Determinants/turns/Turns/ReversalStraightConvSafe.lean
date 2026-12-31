import Turns.ReversalStraightFirstFaceSimple

/-!
# Coefficientwise simple poles for the three radial factors

Each predecessor in the radial recurrence already contains 1−X. Carrying
arbitrary safe numerators in the induction hypothesis lets us discard these
predecessors one factor at a time. The remaining three leading factors are
the two inactive denominators and a single active denominator.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole
variable {R : Type*} [CommRing R]

/-- The coefficient recurrence for multiplication by
L₀(i) − a(1−X)X, with a marking the radial degree. -/
def radialStep (i : Fin 3) (P : ℕ → PS R) (n : ℕ) : PS R :=
  P n * L₀ R i - (if n = 0 then 0 else P (n-1) * (1-X) * X)

private def Tested (r : ℕ) (T : PS R) : Prop :=
  ∀ B : PS R, Safe B → Pole.Poly (output 1 r (T * B))

variable {r n : ℕ} {T U : PS R} {P : ℕ → PS R}

private theorem Tested.mul (h : Tested r T) (hU : Safe U) : Tested r (T*U) := by
  intro B hB
  rw [mul_assoc]
  exact h _ (hU.mul hB)

private theorem Tested.add (h : Tested r T) (g : Tested r U) : Tested r (T+U) := by
  intro B hB
  rw [add_mul,output_add]
  exact (h B hB).add (g B hB)

private theorem Tested.sub (h : Tested r T) (g : Tested r U) : Tested r (T-U) := by
  intro B hB
  rw [sub_mul,output_sub]
  exact (h B hB).sub (g B hB)

/-- Each earlier row remains controlled after any additional radial step. -/
private theorem earlier_step (i : Fin 3)
    (ih : ∀ k < n, Tested r (P k * (1-X))) :
    ∀ k < n, Tested r (radialStep i P k * (1-X)) := by
  intro k hk
  have a := (ih k hk).mul (safe_L₀ i)
  rw [radialStep, sub_mul, mul_right_comm (P k)]
  split
  · rwa [zero_mul, sub_zero]
  · exact a.sub (((ih (k-1) (by omega)).mul Safe.Y).mul (Safe.one.sub Safe.Y))

/-- Restore the leading factor at this degree using the already controlled
predecessor and retaining any previously restored factors in U. -/
private theorem restore_step {i : Fin 3}
    (ih : ∀ k < n, Tested r (P k * (1-X))) (hU : Safe U)
    (h : Tested r (radialStep i P n * U)) :
    Tested r (P n * L₀ R i * U) := by
  rw [radialStep, sub_mul] at h
  by_cases hn : n = 0
  · simpa only [ite_eq_left hn,zero_mul,sub_zero] using h
  rw [ite_eq_right hn] at h
  have b := ((ih (n-1) (by omega)).mul Safe.Y).mul hU
  simpa only [sub_add_cancel] using h.add b

private theorem radial_leading
    (ih : ∀ k < n, Tested r (P k * (1-X)))
    (hp : Pole.Poly (radialStep 0 (radialStep 1 (radialStep 2 P)) n)) :
    Tested r (P n * (L₀ R 0 * L₀ R 1 * L₀ R 2)) := by
  have ih2 := earlier_step 2 ih
  have ih1 := earlier_step 1 ih2
  have a : Tested r (radialStep 0 (radialStep 1 (radialStep 2 P)) n * 1) := by
    rw [mul_one]
    exact fun B hB => (hp.mul hB.poly).output 1 r
  have b := restore_step ih1 Safe.one a
  rw [mul_one] at b
  have c := restore_step ih2 (safe_L₀ 0) b
  rw [mul_assoc] at c
  have d := restore_step ih ((safe_L₀ 1).mul (safe_L₀ 0)) c
  rw [show P n * (L₀ R 0 * L₀ R 1 * L₀ R 2) =
    P n * L₀ R 2 * (L₀ R 1 * L₀ R 0) by ring]
  exact d

private theorem radial_safe (hP : ∀ n, Bound 1 (P n))
    (hp : ∀ n, Pole.Poly (radialStep 0 (radialStep 1 (radialStep 2 P)) n))
    (n r : ℕ) : Tested r (P n * (1-X)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := radial_leading ih (hp n)
    let Q := L₀ R 1 * L₀ R 2
    have hQ : Safe Q := (safe_L₀ _).mul (safe_L₀ _)
    have hq : Local 1 (1-Q) := by
      have t := ((near_L₀ (R := R) 1 (by decide)).mul (near_L₀ 2 (by decide))).localVar
      simpa [Q] using t
    intro B hB
    apply inactive_clear (((hP n).mul (Safe.one.sub Safe.Y).bound).mul hB.bound) hQ hq
    intro D hD
    have ha := active_clear (r := r)
      ((hP n).mul (((hB.mul hD).mul Safe.Y).mul hQ).bound)
    have he : P n * (1-X) * B * Q * D =
        P n * (L₀ R 0 * L₀ R 1 * L₀ R 2) * (B*D) -
        P n * (B * D * X * Q) * C (V 0) := by
      unfold Q L₀
      ring
    rw [he, output_sub, ha, sub_zero]
    exact h _ (hB.mul hD)

/-- A single pole-clearing factor works at every radial and moment order. -/
theorem safe_steps (hP : ∀ n, Bound 1 (P n))
    (hp : ∀ n, Pole.Poly (radialStep 0 (radialStep 1 (radialStep 2 P)) n))
    (n r : ℕ) : Pole.Poly (output 1 r (P n) * (1-X)) := by
  have h := radial_safe hP hp n r 1 Safe.one
  rw [mul_one] at h
  rw [← output_scalar,map_sub,map_one,PowerSeries.map_X]
  exact h

end Turns.Reversal.Straight.First.Face
