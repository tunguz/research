import Turns.ReversalStraightProjection

/-! # Marking after multiplication on the straight boundary -/
noncomputable section
namespace Turns.Reversal.Straight

/-- Numerator terms in B(τ-L)+Vx+ρ(q-ρE)K that retain a denominator. -/
inductive MarkedU : ℕ → ℕ → Prop
  | offset {w a} (h : 2 ≤ w) : MarkedU w a
  | bTau {w a} (hb : 1 ≤ w) (ht : 1 ≤ a) : MarkedU w a
  | kTau {w a} (ht : 2 ≤ a) : MarkedU w a

theorem MarkedU.cost {w a} (h : MarkedU w a) : 2 ≤ w+a := by cases h <;> omega

/-- A denominator from H or a single crossed shift requires D, e or ρ.
A crossed pair loses at least one marked denominator to (Lⱼ-Lₖ)². A
single marked U requires an unmarked U if r = 1. -/
inductive Factor (r : ℕ) (bare : Prop) : ℕ → ℕ → ℕ → Prop
  | regular (w a) : Factor r bare w a 0
  | shift {w a} (hs : ¬bare) (h : 2 ≤ w) : Factor r bare w a 1
  | unpaired {w a z b} (hu : MarkedU w a) (hz : 1 ≤ z ∨ 2 ≤ r) :
      Factor r bare (w+z) (a+b) 1
  | pair {w a u b} (hr : 2 ≤ r) (h₁ : MarkedU w a) (h₂ : MarkedU u b) :
      Factor r bare (w+u) (a+b) 2
  | triple {w a u b v c} (hr : 3 ≤ r) (h₁ : MarkedU w a) (h₂ : MarkedU u b)
      (h₃ : MarkedU v c) : Factor r bare (w+u+v) (a+b+c) 3

inductive Product (r : ℕ) (bare : Prop) : ℕ → ℕ → ℕ → Prop
  | nil : Product r bare 0 0 0
  | cons {w a n v b m} (t : Factor r bare w a n) (ts : Product r bare v b m) :
      Product r bare (w+v) (a+b) (n+m)

def Safe (r : ℕ) (bare : Prop) (w a n : ℕ) :=
  2*n ≤ w+a ∧ (r = 1 → w+a = 2*n → a = 0) ∧ (bare → r = 1 → 3*n ≤ w+a)

theorem Factor.safe {r bare w a n} (h : Factor r bare w a n) : Safe r bare w a n := by
  unfold Safe
  cases h with
  | regular => omega
  | shift hs hw => exact ⟨by omega, by omega, fun hb => (hs hb).elim⟩
  | unpaired hu hz => have := hu.cost; omega
  | pair hr h₁ h₂ => have := h₁.cost; have h := h₂.cost; omega
  | triple hr h₁ h₂ h₃ => have := h₁.cost; have h := h₂.cost; have g := h₃.cost; omega

theorem Product.safe {r bare w a n} (h : Product r bare w a n) : Safe r bare w a n := by
  induction h with
  | nil => unfold Safe; omega
  | cons t ts ih =>
    obtain ⟨h₁,h₂,h₃⟩ := t.safe
    obtain ⟨g₁,g₂,g₃⟩ := ih
    exact ⟨by omega, fun hr he => by specialize h₂ hr; specialize g₂ hr; omega,
      fun hb hr => by specialize h₃ hb hr; specialize g₃ hb hr; omega⟩

def bare (d : Exp) := d 0 = 0 ∧ d 1 = 0 ∧ d 5 = 0

/-- n is the sum of marked orders after multiplication. The denominator
count b may overestimate n, as numerators can cancel denominators. -/
def Supported (d : Exp) (k : ℕ) :=
  ∃ r a b n : ℕ, 0 < r ∧ n ≤ b ∧ Product r (bare d) (weight d) a b ∧
    k + a + r ≤ 2*n

theorem Supported.bound {d : Exp} {k : ℕ} (h : Supported d k) : k+1 ≤ weight d := by
  obtain ⟨r,a,b,n,hr,hb,hp,hm⟩ := h
  have := hp.safe.1
  omega

theorem Supported.even_bound {d : Exp} {k : ℕ} (h : Supported d k)
    (hk : k % 2 = 0) : k+2 ≤ weight d := by
  obtain ⟨r,a,b,n,hr,hb,hp,hm⟩ := h
  obtain ⟨hw,ha,_⟩ := hp.safe
  by_cases h1 : r = 1
  · specialize ha h1
    omega
  · omega

theorem Supported.odd_equality {d : Exp} {k : ℕ} (h : Supported d k)
    (he : weight d = k+1) :
    ∃ n, 2*n = k+1 ∧ Product 1 (bare d) (weight d) 0 n := by
  obtain ⟨r,a,b,n,hr,hb,hp,hm⟩ := h
  obtain ⟨hw,ha,_⟩ := hp.safe
  have hr' : r = 1 := by omega
  have ha' : a = 0 := ha hr' (by omega)
  subst r a
  exact ⟨b,by omega,hp⟩

theorem Supported.even_equality {d : Exp} {k : ℕ} (h : Supported d k)
    (hk : 2 ≤ k) (he : weight d = k+2) (hd : bare d) :
    ∃ a n, 2*n = k+a+2 ∧ Product 2 (bare d) (weight d) a n := by
  obtain ⟨r,a,b,n,hr,hb,hp,hm⟩ := h
  obtain ⟨hw,_,hc⟩ := hp.safe
  specialize hc hd
  have hr' : r = 2 := by omega
  subst r
  exact ⟨a,b,by omega,hp⟩

open Finset

def keep (stage : Bool) (k : ℕ) (d : Exp) : Prop :=
  weight d = k ∧ d 5 = 0 ∧ (stage = true → bare d)

open scoped Classical in
def slice (stage : Bool) (k : ℕ) : Finset Exp :=
  (Finset.Iic (fun _ : Fin 6 => k)).filter (keep stage k)

theorem mem_slice {stage : Bool} {k : ℕ} {d : Exp} :
    d ∈ slice stage k ↔ keep stage k d := by
  classical
  rw [slice, mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h i
  by_cases hi : i = 5
  · subst i
    exact h.2.1.le.trans (Nat.zero_le _)
  have hw : 1 ≤ wt i := by unfold wt; split_ifs <;> omega
  have hl := Finset.single_le_sum (f := fun i => wt i * d i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.le_mul_of_pos_left _ hw).trans (hl.trans h.1.le)

end Turns.Reversal.Straight
