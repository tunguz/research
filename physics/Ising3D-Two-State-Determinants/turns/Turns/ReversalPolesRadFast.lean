import Turns.ReversalPolesChartPack

/-!
# Reusable checked values for the nonzero chart

The basis polynomials are used repeatedly. A summary records an exact
integer evaluation, an upper bound on the sum of the coefficients and
coordinatewise degree bounds. The evaluation is at a fixed mixed-radix
substitution. No reliance on the generator is needed.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad.Fast
open _root_.Turns.Reversal.Poles.Rad.Kronecker Polynomial

structure Summary where
  bits : ℕ
  mass : ℕ
  bounds : Exp

def Correct (B : Exp) (w : ℕ) (s : Summary) (u : Chain) : Prop :=
  (poly B u).eval (2^w) = s.bits ∧ (poly B u).eval 1 ≤ s.mass ∧ Covers s.bounds u

def summarize (B : Exp) (w : ℕ) (s : Summary) (u : Chain) : Bool :=
  Nat.beq (number B w u) s.bits && Nat.ble (mass u) s.mass && decide (bound u ≤ s.bounds)

theorem summarized {B : Exp} {w : ℕ} {s : Summary} {u : Chain}
    (h : summarize B w s u = true) : Correct B w s u := by
  simp only [summarize, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at h
  exact ⟨(number_eq B w u).symm.trans h.1.1,
    (mass_eq B u).symm.le.trans h.1.2, fun x hx => (covers_bound _ _ hx).trans h.2⟩

def combine (s t : Summary) : Summary :=
  ⟨Nat.add s.bits t.bits, Nat.add s.mass t.mass, supE s.bounds t.bounds⟩

theorem Correct.append {B : Exp} {w : ℕ} {s t : Summary} {u v : Chain}
    (hs : Correct B w s u) (ht : Correct B w t v) :
    Correct B w (combine s t) (u ++ v) := by
  unfold Correct combine
  rw [poly_append, eval_add, eval_add, hs.1, ht.1, supE_eq]
  exact ⟨rfl, Nat.add_le_add hs.2.1 ht.2.1,
    covers_append (fun i hi => le_sup_of_le_left (hs.2.2 i hi))
      (fun i hi => le_sup_of_le_right (ht.2.2 i hi))⟩

abbrev Values := List (Summary × Summary)

def CorrectPairs (B : Exp) (w : ℕ) (ss : Values) (ps : Pairs) : Prop :=
  List.Forall₂ (fun s p => Correct B w s.1 p.1 ∧ Correct B w s.2 p.2) ss ps

def sums (f : Summary → ℕ) : Values → ℕ :=
  List.rec 0 fun t _ s => Nat.add (Nat.mul (f t.1) (f t.2)) s

def fit (B : Exp) (ss : Values) : Bool :=
  ss.all fun t => decide (t.1.bounds + t.2.bounds ≤ B)

private theorem estimates {B : Exp} {w : ℕ} {ss : Values} {ps : Pairs}
    (hu : CorrectPairs B w ss ps) (hf : fit B ss = true) :
    (poly B (products ps)).eval (2^w) = sums Summary.bits ss ∧
    (poly B (products ps)).eval 1 ≤ sums Summary.mass ss ∧
    Covers B (products ps) := by
  unfold CorrectPairs at hu
  induction hu with
  | nil => simp [products, poly, sums, Covers]
  | @cons s p ss ps e _ ih =>
    change (decide (s.1.bounds + s.2.bounds ≤ B) && fit B ss) = true at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨he, hm, hv⟩ := ih hf.2
    obtain ⟨⟨h₁,h₂,h₃⟩,⟨g₁,g₂,g₃⟩⟩ := e
    have hg : Covers B (mul p.1 p.2) := by
      intro t ht
      obtain ⟨x,hx,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
      exact (add_le_add (h₃ x hx) (g₃ y hy)).trans hf.1
    rw [show products (p::ps) = mul p.1 p.2 ++ products ps from rfl,
      poly_append, poly_mul, eval_add, eval_add, eval_mul, eval_mul, h₁, g₁, he]
    exact ⟨rfl, Nat.add_le_add (Nat.mul_le_mul h₂ g₂) hm, covers_append hg hv⟩

def check (B : Exp) (w n : ℕ) (T : Chain) (ss : Values) : Bool :=
  let t := neg T
  Nat.ble 2 w && decide (bound t ≤ B) && fit B ss &&
    Nat.blt (mass t + sums Summary.mass ss) (2^w) &&
    CycleFinite.maskCheck w n (number B w t + sums Summary.bits ss)

theorem checked {B : Exp} {w n : ℕ} {T : Chain} {ss : Values} {ps : Pairs}
    (hu : CorrectPairs B w ss ps) (h : check B w n T ss = true) :
    ev T = ev (products ps) := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,ht⟩,hs⟩,hc⟩,hm⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := estimates hu hs
  have hv : Covers B (neg T ++ products ps) :=
    covers_append (fun x hx => (covers_bound _ x hx).trans ht) h₃
  have hc' : (poly B (neg T ++ products ps)).eval 1 < 2 ^ w := by
    rw [poly_append,eval_add,← mass_eq B]
    exact lt_of_le_of_lt (Nat.add_le_add_left h₂ _) hc
  rw [number_eq,← h₁,← eval_add,← poly_append] at hm
  have he := restore_zero hv (CycleFinite.three_dvd_of_mask hw
    (fun i => (CycleFinite.coeff_le_eval_one _ i).trans_lt hc') hm)
  rw [ev_append,ev_neg,neg_add_eq_zero] at he
  exact he

end Turns.Reversal.Poles.Rad.Fast
