import Turns.ReversalProjectionMoments

/-!
# Constant-term projection in three independent phases

A cyclic symmetry of the input suffices to combine all eight terms.
The lower bound in active axes uses total negative degree, so covers
products with arbitrary positive powers on any of the three axes.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments
open PowerSeries Finset

abbrev Exponents := ℤ × ℤ × ℤ
abbrev Phases (R : Type*) [CommRing R] := AddMonoidAlgebra R Exponents
variable {R : Type*} [CommRing R]

def rotate : Equiv.Perm Exponents where
  toFun e := (e.2.1, e.2.2, e.1)
  invFun e := (e.2.2, e.1, e.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def Symm (F : Phases R) : Prop := ∀ e, F.coeff (rotate e) = F.coeff e

theorem Symm.invariance {F : Phases R} (h : Symm F) :
    Finsupp.equivMapDomain rotate F.coeff = F.coeff := by
  ext e
  rw [Finsupp.equivMapDomain_apply, ← h (rotate.symm e), rotate.apply_symm_apply]

/-- Apply three independent univariate moment functionals. -/
def project (F : Phases R) (a b c : ℤ → R) : R :=
  F.coeff.sum fun e r => r * a e.1 * b e.2.1 * c e.2.2

theorem Symm.rot {F : Phases R} (h : Symm F) (a b c : ℤ → R) :
    project F a b c = project F c a b := by
  unfold project
  conv_lhs => rw [← h.invariance, Finsupp.sum_equivMapDomain]
  apply Finsupp.sum_congr
  intro e _
  change _ * a e.2.1 * b e.2.2 * c e.1 = _
  ring

/-- Projection for arbitrary moment values, including positive characteristic. -/
theorem tensor {F : Phases R} (h : Symm F) (w z : ℤ → R) :
    let s := fun j => w j + 2 * z j
    project F s s s =
      project F w w w + 6 * project F z w w + 12 * project F z z w + 8 * project F z z z := by
  intro s
  have he : project F s s s =
      project F w w w +
      2 * (project F z w w + project F w z w + project F w w z) +
      4 * (project F z z w + project F w z z + project F z w z) + 8 * project F z z z := by
    simp only [project, ← Finsupp.sum_add, Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro e _
    dsimp [s]
    ring
  rw [he, h.rot w z w, h.rot w w z, h.rot w z z, h.rot z w z]
  ring

/-- Each one-axis functional agrees with the spatial moment after re-expansion. -/
theorem spatial_tensor {S : Type*} [CommRing S] {F : Phases S} (h : Symm F)
    (f : R⟦X⟧ →+* S) {x : S} (hx : x * f X = 1) (t : ℤ → S)
    (ht : ∀ j, Spatial x j (t j)) :
    let w := f ∘ omegaSeries R
    let z := f ∘ xi R
    project F t t t =
      project F w w w + 6 * project F z w w + 12 * project F z z w + 8 * project F z z z := by
  have e : t = fun j => f (omegaSeries R j) + 2 * f (xi R j) := by
    funext j
    rw [(spatial_iff f hx j (t j)).mp (ht j), map_add, map_mul, map_ofNat]
  rw [e]
  exact tensor h (f ∘ omegaSeries R) (f ∘ xi R)

/-- Total pole order in the three phases. -/
def cost (e : Exponents) : ℕ := (-e.1).toNat + (-e.2.1).toNat + (-e.2.2).toNat

theorem cost_add (e d : Exponents) : cost (e+d) ≤ cost e + cost d := by
  simp only [cost, Prod.fst_add, Prod.snd_add]
  omega

def Bounded (F : Phases R) (n : ℕ) : Prop := ∀ e ∈ F.coeff.support, cost e ≤ n

variable {F G : Phases R} {m n : ℕ}

theorem Bounded.mono (hf : Bounded F n) (hm : n ≤ m) : Bounded F m :=
  fun e he => (hf e he).trans hm

theorem Bounded.add (hf : Bounded F n) (hg : Bounded G n) : Bounded (F + G) n := by
  intro e he
  by_contra h
  have hF := Finsupp.notMem_support_iff.mp (fun h' => h (hf e h'))
  have hG := Finsupp.notMem_support_iff.mp (fun h' => h (hg e h'))
  exact Finsupp.mem_support_iff.mp he (by simp [hF, hG])

theorem Bounded.mul (hf : Bounded F m) (hg : Bounded G n) : Bounded (F * G) (m+n) := by
  classical
  intro e he
  by_contra h
  apply Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  apply ite_eq_right
  intro hij
  apply h
  rw [← hij]
  exact (cost_add i j).trans (Nat.add_le_add (hf i hi) (hg j hj))

theorem bounded_single (e : Exponents) (r : R) (h : cost e ≤ n) :
    Bounded (AddMonoidAlgebra.single e r) n := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_single] at hd
  have hde : d = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hd)
  rwa [hde]

theorem bounded_one : Bounded (1 : Phases R) 0 :=
  bounded_single 0 1 (by decide)

theorem Bounded.pow (hf : Bounded F m) (k : ℕ) : Bounded (F^k) (m*k) := by
  induction k with
  | zero => simpa using (bounded_one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hf

/-- Apply the active functional on the first k axes, with all axes after
those inactive. -/
def active (w z : ℤ → R) (F : Phases R) (k : ℕ) : R :=
  project F (if 1 ≤ k then z else w) (if 2 ≤ k then z else w)
    (if 3 ≤ k then z else w)

theorem active_vanish (w z : ℤ → R) (hz : ∀ j, 0 ≤ j → z j = 0)
    (hf : Bounded F n) (h : n < m) (hm : m ≤ 3) : active w z F m = 0 := by
  unfold active project Finsupp.sum
  refine sum_eq_zero fun e he => ?_
  have hc := hf e he
  unfold cost at hc
  by_cases h₁ : 0 ≤ e.1
  · simp [show 1 ≤ m by omega, hz e.1 h₁]
  by_cases h₂ : 0 ≤ e.2.1
  · simp [show 2 ≤ m by omega, hz e.2.1 h₂]
  simp [show 3 ≤ m by omega, hz e.2.2 (by omega)]

theorem J_vanish {S : Type*} [CommRing S] (f : R⟦X⟧ →+* S) {P : Phases S}
    (hp : Bounded P n) (h : n < m) (hm : m ≤ 3) :
    active (f ∘ omegaSeries R) (f ∘ xi R) P m = 0 := by
  apply active_vanish _ _ _ hp h hm
  intro j hj
  simp [xi_eq, not_lt_of_ge hj]

end Turns.Reversal.ProjectionMoments
