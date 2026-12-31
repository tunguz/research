import Turns.ReversalStraightFirst
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Reduction after the first change of scale

Given the degree bound at infinity, this file proves the gain estimate,
convergence at each degree, and compatibility of the resulting infinite
sum with the finite top-degree calculation.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity

open Finset Filter First
open scoped Topology

variable {K : Type*} [NormedField K] {x : Point K} {χ : K} {n : ℕ}
  {a : Exp → K} {d : Exp}

def main (d : Exp) := d 0 + d 1 + d 2 + d 5
def aux (d : Exp) := d 3 + d 4
def slow (x : Point K) := max ‖x 3‖ ‖x 4‖

def scaled (x : Point K) (χ : K) (n : ℕ) (a : Exp → K) (d : Exp) :=
  mono x d * a d / χ^n

def top (n : ℕ) : Finset Exp :=
  (Iic (fun _ : Fin 6 => n)).filter fun d => main d = n ∧ aux d = 0

theorem mem_top : d ∈ top n ↔ main d = n ∧ aux d = 0 := by
  rw [top, mem_filter, and_iff_right_iff_imp, mem_Iic]
  rintro ⟨hm,ha⟩ i
  unfold main at hm
  unfold aux at ha
  fin_cases i <;> simp <;> omega

theorem mono_bound (x : Point K) (d : Exp) :
    ‖mono x d‖ ≤ base x ^ main d * slow x ^ aux d := by
  have h : max (max ‖x 0‖ ‖x 1‖) (max ‖x 2‖ ‖x 5‖) ≤ base x := le_rfl
  have h' : max ‖x 3‖ ‖x 4‖ ≤ slow x := le_rfl
  simp only [max_le_iff] at h h'
  obtain ⟨⟨h0,h1⟩,h2,h5⟩ := h
  obtain ⟨h3,h4⟩ := h'
  have hp : 0 ≤ base x := (norm_nonneg _).trans h0
  have hq : 0 ≤ slow x := (norm_nonneg _).trans h3
  rw [mono_norm]
  simp only [Fin.prod_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Finset.univ_eq_empty, prod_empty, mul_one]
  change ‖x 0‖ ^ d 0 * (‖x 1‖ ^ d 1 * (‖x 2‖ ^ d 2 *
    (‖x 3‖ ^ d 3 * (‖x 4‖ ^ d 4 * ‖x 5‖ ^ d 5)))) ≤ _
  calc
    _ ≤ base x ^ d 0 * (base x ^ d 1 * (base x ^ d 2 *
        (slow x ^ d 3 * (slow x ^ d 4 * base x ^ d 5)))) := by gcongr
    _ = _ := by unfold main aux; simp only [pow_add]; ring

def Supported (n : ℕ) (a : Exp → K) :=
  ∀ d, a d ≠ 0 → n ≤ main d ∧ ‖a d‖ ≤ 1

theorem Supported.gain (h : Supported n a) (hc : χ ≠ 0) (hs : ‖χ‖ = base x)
    (ha : a d ≠ 0) :
    ‖scaled x χ n a d‖ ≤ ‖χ‖^(main d - n) * slow x ^ aux d := by
  rw [scaled, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hc) _),
    mul_right_comm, ← pow_add, Nat.sub_add_cancel (h d ha).1, hs, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h d ha).2).trans (mono_bound x d)

theorem Supported.off_top (h : Supported n a) (hc : χ ≠ 0) (hs : ‖χ‖ = base x)
    (hx : Small x) (hd : d ∉ top n) : ‖scaled x χ n a d‖ < 1 := by
  by_cases ha : a d = 0
  · simp [scaled,ha]
  apply (h.gain hc hs ha).trans_lt
  have hp : ‖χ‖ < 1 := by
    rw [hs]
    exact max_lt (max_lt (hx _) (hx _)) (max_lt (hx _) (hx _))
  have hq : slow x < 1 := max_lt (hx _) (hx _)
  have hq' : 0 ≤ slow x := (norm_nonneg _).trans (le_max_left _ _)
  by_cases he : main d = n
  · rw [he, Nat.sub_self, pow_zero, one_mul]
    exact pow_lt_one₀ hq' hq (fun hz => hd (mem_top.mpr ⟨he,hz⟩))
  have hlt : n < main d := (h d ha).1.lt_of_ne (Ne.symm he)
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ hq' hq.le)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hp (Nat.sub_pos_of_lt hlt).ne')

theorem Supported.decays (h : Supported n a) (hc : χ ≠ 0) (hx : Small x) :
    Tendsto (scaled x χ n a) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht := pow_pos (norm_pos_iff.mpr hc) n
  filter_upwards [mono_uniform hx (mul_pos he ht)] with d hd
  rw [dist_zero_right, scaled, norm_div, norm_pow, div_lt_iff₀ ht, norm_mul]
  have ha : ‖a d‖ ≤ 1 := by
    by_cases ha : a d = 0
    · simp [ha]
    exact (h d ha).2
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hd

variable [IsUltrametricDist K]

theorem Supported.sums [CompleteSpace K] (h : Supported n a) (hc : χ ≠ 0) (hx : Small x) :
    Summable (scaled x χ n a) :=
  (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr (h.decays hc hx)

/-- The full scaled coefficient and the finite top-degree contribution.
Only finitely many monomials can occur in the latter. -/
def Row (x : Point K) (χ : K) (n : ℕ) (s t : K) : Prop :=
  ∃ a : Exp → K, Supported n a ∧ HasSum (scaled x χ n a) s ∧
    ∑ d ∈ top n, scaled x χ n a d = t

theorem Row.congr {s t : K} (h : Row x χ n s t)
    (hc : χ ≠ 0) (hs : ‖χ‖ = base x) (hx : Small x) : ‖s - t‖ < 1 := by
  obtain ⟨a,ha,hu,rfl⟩ := h
  let f := scaled x χ n a
  let g := fun d => if d ∈ top n then f d else 0
  have hg : HasSum g (∑ d ∈ top n, f d) := by
    have hg : HasSum g (∑ d ∈ top n, g d) :=
      hasSum_sum_of_ne_finset_zero (s := top n) (f := g) (fun d hd => ite_eq_right hd)
    rwa [sum_congr (s₂ := top n) (g := f) rfl (fun d hd => show g d = f d from ite_eq_left hd)] at hg
  apply Leading.norm_sum_lt zero_lt_one (hu.sub hg)
  intro d
  by_cases hd : d ∈ top n
  · simp [g,f,hd]
  · rw [show g d = 0 from ite_eq_right hd, sub_zero]
    exact ha.off_top hc hs hx hd

end Turns.Reversal.Straight.Infinity
