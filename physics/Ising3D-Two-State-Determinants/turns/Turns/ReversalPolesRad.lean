import Turns.ReversalPolesRadDAG
import Turns.ReversalPolesChartFinite

/-!
# The nonzero r chart

This file reduces the eleven required radical memberships to exact finite
computations on lists of natural numbers. The derivation and three reduction
witnesses must be supplied for the chosen inputs.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad
open MvPolynomial

def q0 : Chain := [
  term 0 1 0 0 0 1,
  term 0 0 1 0 0 2,
  term 0 0 0 1 0 1,
  term 0 1 0 0 1 1]

theorem ev_q0 : ev q0 = X 5 + X 1*X 6 + X 1 - X 4 := by
  simp [q0, ev, evTerm, term, Finite.two]
  ring

def q1 : Chain := [
  term 0 1 0 0 0 1,
  term 0 0 2 0 0 1,
  term 0 1 0 0 1 1,
  term 0 0 1 0 1 2]

theorem ev_q1 : ev q1 = X 4^2 + X 1*X 6 - X 4*X 6 + X 1 := by
  simp [q1, ev, evTerm, term, Finite.two]
  ring

def q2 : Chain := [
  term 0 1 0 0 0 2,
  term 0 0 1 0 0 2,
  term 0 1 1 0 0 1,
  term 0 1 0 0 1 2,
  term 0 0 1 0 1 1]

theorem ev_q2 : ev q2 = X 1*X 4 - X 1*X 6 + X 4*X 6 - X 1 - X 4 := by
  simp [q2, ev, evTerm, term, Finite.two]
  ring

def q3 : Chain := [
  term 0 1 0 0 0 2,
  term 0 0 1 0 0 2,
  term 1 0 1 0 0 1,
  term 0 1 0 0 1 2,
  term 0 0 1 0 1 2]

theorem ev_q3 : ev q3 = X 0*X 4 - X 1*X 6 - X 4*X 6 - X 1 - X 4 := by
  simp [q3, ev, evTerm, term, Finite.two]
  ring

def q4 : Chain := [
  term 0 2 0 0 0 1,
  term 0 0 1 0 0 1,
  term 0 1 0 0 1 1,
  term 0 0 1 0 1 2]

theorem ev_q4 : ev q4 = X 1^2 + X 1*X 6 - X 4*X 6 + X 4 := by
  simp [q4, ev, evTerm, term, Finite.two]
  ring

def q5 : Chain := [
  term 0 1 0 0 0 1,
  term 1 1 0 0 0 1,
  term 0 1 0 0 1 1]

theorem ev_q5 : ev q5 = X 0*X 1 + X 1*X 6 + X 1 := by
  simp [q5, ev, evTerm, term]
  ring

def q6 : Chain := [
  term 2 0 0 0 0 2,
  term 0 1 0 0 0 2,
  term 1 0 0 0 1 1,
  term 0 1 0 0 1 2,
  term 0 0 1 0 1 1,
  term 0 0 1 0 2 1]

theorem ev_q6 : ev q6 = X 4*X 6^2 - X 0^2 + X 0*X 6 - X 1*X 6 + X 4*X 6 - X 1 := by
  simp [q6, ev, evTerm, term, Finite.two]
  ring

def q7 : Chain := [
  term 2 0 0 0 0 2,
  term 0 1 0 0 0 1,
  term 0 0 1 0 0 1,
  term 1 0 0 0 1 1,
  term 0 1 0 0 1 2,
  term 0 0 1 0 1 1,
  term 0 1 0 0 2 1]

theorem ev_q7 : ev q7 = X 1*X 6^2 - X 0^2 + X 0*X 6 - X 1*X 6 + X 4*X 6 + X 1 + X 4 := by
  simp [q7, ev, evTerm, term, Finite.two]
  ring

def q8 : Chain := [
  term 1 0 0 0 0 2,
  term 2 0 0 0 0 2,
  term 0 1 0 0 0 2,
  term 0 0 1 0 0 1,
  term 0 0 0 0 1 1,
  term 1 0 0 0 1 1,
  term 0 1 0 0 1 2,
  term 0 0 1 0 1 1,
  term 1 0 0 0 2 1,
  term 0 0 0 0 3 2]

theorem ev_q8 : ev q8 = X 0*X 6^2 - X 6^3 - X 0^2 + X 0*X 6 - X 1*X 6 + X 4*X 6 - X 0 - X 1 + X 4 + X 6 := by
  simp [q8, ev, evTerm, term, Finite.two]
  ring

def q9 : Chain := [
  term 1 0 0 0 0 2,
  term 2 0 0 0 0 2,
  term 0 0 0 0 1 1,
  term 1 0 0 0 1 1,
  term 2 0 0 0 1 1,
  term 0 0 0 0 3 2]

theorem ev_q9 : ev q9 = X 0^2*X 6 - X 6^3 - X 0^2 + X 0*X 6 - X 0 + X 6 := by
  simp [q9, ev, evTerm, term, Finite.two]
  ring

def q10 : Chain := [
  term 1 0 0 0 0 2,
  term 3 0 0 0 0 1,
  term 0 0 0 0 1 1,
  term 0 0 0 0 3 2]

theorem ev_q10 : ev q10 = X 0^3 - X 6^3 - X 0 + X 6 := by
  simp [q10, ev, evTerm, term, Finite.two]
  ring

def targets : Fin 11 → Chain := ![q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]


def check (G : Base) (ds : Rules) (c : Fin 11 → Reduction) : Bool :=
  verify G ds && (List.finRange 11).all fun j => verifyCube (derive G ds) (targets j) (c j)

theorem radical_checks {J : Ideal Poly} {G : Base} {ds : Rules} {c : Fin 11 → Reduction}
    (hG : Valid J G) (hc : check G ds c = true) : RadicalChecks J := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  have he (j : Fin 11) := verifyCube_sound (derive_valid hG hc.1) (hc.2 j (by simp))
  unfold RadicalChecks
  dsimp only
  rw [← ev_q0, ← ev_q1, ← ev_q2, ← ev_q3, ← ev_q4, ← ev_q5, ← ev_q6, ← ev_q7, ← ev_q8, ← ev_q9, ← ev_q10]
  exact ⟨he 0, he 1, he 2, he 3, he 4, he 5, he 6, he 7, he 8, he 9, he 10⟩

structure Input where
  n : ℕ
  F : List ℕ
  G : Chain

def InputsMatch (R : ℕ → Poly) (xs : List Input) : Prop :=
  ∀ i ∈ xs, active i.n ∧ i.n ≠ 18 ∧ row R i.n = Finite.polynomial i.F

def checkInputs (xs : List Input) : Bool :=
  xs.all fun i => agree i.G (restrict i.F)

theorem inputs_valid {R : ℕ → Poly} {xs : List Input}
    (hx : InputsMatch R xs) (hv : checkInputs xs = true) :
    Valid (subIdeal R rChart) (xs.map Input.G) := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hn,h18,hr⟩ := hx i hi
  exact row_mem _ hn h18 hr ((List.all_eq_true.mp hv) i hi)

/-- With a checked sequence of derived rows and the eleven Frobenius
reductions, all chart hypotheses follow. -/
theorem chart_checks {R : ℕ → Poly} {xs : List Input} {ds : Rules} {c : Fin 11 → Reduction}
    (ha : Finite.ArchiveRows R) (hx : InputsMatch R xs) (hv : checkInputs xs = true)
    (hc : check (xs.map Input.G) ds c = true) : ChartChecks R :=
  Finite.chart_checks ha (radical_checks (inputs_valid hx hv) hc)

end Turns.Reversal.Poles.Rad
