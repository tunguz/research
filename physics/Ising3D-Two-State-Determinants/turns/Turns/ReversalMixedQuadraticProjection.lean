import Turns.ReversalMixedQuadraticSum

/-!
# The recurrence for a moving double pole

Proper fractions remain proper after removing the constant term and
dividing by X. This makes the pole projection commute with the backward
shift even though multiplication by X does not commute with projection.
-/

noncomputable section
namespace Turns.ReversalMixed.QPower
open PowerSeries Decay Decay.PoleGroup
open scoped Polynomial

variable {R : Type*} [CommRing R]

private theorem left_shift {A : R[X]} {z : R⟦X⟧} (h : Proper A z) :
    Proper A (tail 1 z) := by
  obtain ⟨p,hp,hd⟩ := h
  let q := p - (trunc 1 z) * A
  have he : tail 1 z * (↑A : R⟦X⟧) * X = (q : R⟦X⟧) := by
    rw [mul_right_comm, show tail 1 z * X = z - ↑(trunc 1 z) by simpa using tail_mul 1 z,
      sub_mul, hp]
    simp only [q, Polynomial.coe_sub, Polynomial.coe_mul]
  refine ⟨q.divX, ?_, ?_⟩
  · ext1 n
    rw [← coeff_succ_mul_X, he, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_divX]
  · by_cases hz : q = 0
    · rw [hz,Polynomial.divX_zero, Polynomial.degree_zero]
      exact lt_of_le_of_lt bot_le hd
    apply lt_of_lt_of_le (Polynomial.degree_divX_lt hz)
    refine (Polynomial.degree_sub_le _ _).trans (max_le hd.le ?_)
    have ht : (trunc 1 z).degree ≤ 0 := by
      rw [trunc_one_left]
      exact Polynomial.degree_C_le
    exact (Polynomial.degree_mul_le _ _).trans ((add_le_add_left ht _).trans
      (le_of_eq (zero_add _)))

variable [Nontrivial R] {G : PoleGroup R}

structure Pair (G : PoleGroup R) (z f : R⟦X⟧) : Prop where
  left : f ∈ G.split.left
  right : z - f ∈ G.split.right

namespace Pair
variable {z f u v : R⟦X⟧}

theorem add (h : Pair G z f) (g : Pair G u v) : Pair G (z+u) (f+v) :=
  ⟨G.split.left.add_mem h.left g.left, by
    rw [add_sub_add_comm]
    exact G.split.right.add_mem h.right g.right⟩

theorem sub (h : Pair G z f) (g : Pair G u v) : Pair G (z-u) (f-v) :=
  ⟨G.split.left.sub_mem h.left g.left, by
    rw [sub_sub_sub_comm]
    exact G.split.right.sub_mem h.right g.right⟩

theorem zero (G : PoleGroup R) : Pair G 0 0 :=
  ⟨G.split.left.zero_mem, by rw [sub_self]; exact G.split.right.zero_mem⟩

theorem shift (h : Pair G z f) (hX : Polynomial.X ∈ G.away) :
    Pair G (tail 1 z) (tail 1 f) := by
  obtain ⟨A,hA,hp⟩ := G.left_iff.mp h.left
  refine ⟨G.left_iff.mpr ⟨A,hA,left_shift hp⟩, ?_⟩
  rw [show tail 1 z - tail 1 f = tail 1 (z - f) by ext1 n; simp [coeff_tail]]
  exact (G.right_tail_iff 1 hX).mpr h.right

theorem scale (h : Pair G z f) (a : R) : Pair G (C a * z) (C a * f) := by
  have hz : z ∈ G.split.ambient := by
    have := G.split.ambient.add_mem (G.split.rmem h.right) (G.split.lmem h.left)
    rwa [sub_add_cancel] at this
  have hc := G.split.ambient.mul_mem (G.split.rmem (G.C_right a)) hz
  have he := G.split.part_mem hc
  rw [G.part_C_mul a hz,G.part_of_split h.left h.right] at he
  exact ⟨he.1,he.2⟩

end Pair

def lines (f : ℕ → ℕ → R⟦X⟧) (j k n : ℕ) : R := coeff n (f j k)

def step (c M : R) (f : ℕ → ℕ → R⟦X⟧) (j k : ℕ) : R⟦X⟧ :=
  tail 1 (f j k) - C c * f j k +
    (if j = 0 then 0 else C (M^2) * f (j-1) k - C c * tail 1 (f (j-1) k)) +
    (if k = 0 then 0 else f j (k-1))

omit [Nontrivial R] in
theorem lines_step (c M : R) (f : ℕ → ℕ → R⟦X⟧) :
    lines (step c M f) = applyF c M (lines f) := by
  funext j k n
  simp only [lines,step,applyF,map_add,map_sub,coeff_C_mul,coeff_tail,apply_ite (coeff n), map_zero]

omit [Nontrivial R] in
theorem map_applyF {S : Type*} [CommRing S] (φ : R →+* S)
    (c M : R) (f : ℕ → ℕ → ℕ → R) :
    applyF (φ c) (φ M) (fun j k n => φ (f j k n)) =
      fun j k n => φ (applyF c M f j k n) := by
  funext j k n
  simp only [applyF,map_add,map_sub,map_mul,map_pow,apply_ite φ, map_zero]

theorem pair_step (c M : R) (hX : Polynomial.X ∈ G.away) {z f : ℕ → ℕ → R⟦X⟧}
    (h : ∀ j k, Pair G (z j k) (f j k)) (j k : ℕ) :
    Pair G (step c M z j k) (step c M f j k) := by
  unfold step
  apply Pair.add
  · apply Pair.add
    · exact ((h j k).shift hX).sub ((h j k).scale c)
    · split
      · exact Pair.zero _
      · exact ((h _ _).scale _).sub (((h _ _).shift hX).scale _)
  · split
    · exact Pair.zero _
    · exact h _ _

theorem recurrence (c M : R) (hX : Polynomial.X ∈ G.away) {z : ℕ → ℕ → R⟦X⟧}
    (ha : ∀ j k, z j k ∈ G.split.ambient)
    (hr : ∀ j k, step c M (step c M z) j k ∈ G.split.right) (j k n : ℕ) :
    applyF c M (applyF c M (lines (fun j k => G.split.part (z j k)))) j k n = 0 := by
  let f (j k : ℕ) := G.split.part (z j k)
  have h : ∀ j k, Pair G (z j k) (f j k) := by
    intro j k
    obtain ⟨hl,hr⟩ := G.split.part_mem (ha j k)
    exact ⟨hl, hr⟩
  have hp := pair_step c M hX (pair_step c M hX h) j k
  have hv := G.part_of_split hp.left hp.right
  rw [Projection.part_away _ (hr j k)] at hv
  rw [← lines_step,← lines_step, lines, ← hv, map_zero]

end Turns.ReversalMixed.QPower
