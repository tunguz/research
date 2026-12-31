import Turns.ReversalNormCalcRun
import Ising.Shared.Lattice.Coefficients.KroneckerDigits
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Why the central packed digit is the spatial constant term

The six variables track separate nonnegative counts of positive and negative
rays. The map to the Laurent ring records their signed differences. Other
packed positions are allowed to collide; only the central one must be exact.
-/

noncomputable section
namespace Turns.ReversalNorm
open MvPolynomial Finset

abbrev Exps := Fin 6 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 6) ℕ
abbrev Site := Fin 3 → ℤ
abbrev Phase := AddMonoidAlgebra ℤ Site

def displacement (d : Exps) : Site :=
  ![(d 0:ℤ) - d 1, (d 2:ℤ) - d 3, (d 4:ℤ) - d 5]

def rays : Fin 6 → Site :=
  ![![1,0,0], ![-1,0,0], ![0,1,0], ![0,-1,0], ![0,0,1], ![0,0,-1]]

def expand : Poly →+* Phase :=
  eval₂Hom (Nat.castRingHom Phase) (fun i => AddMonoidAlgebra.single (rays i) 1)

def position (d : Exps) : ℕ :=
  703*d 0 + 701*d 1 + 1369*d 2 + 35*d 3 + 1404*d 4

def values (b : ℕ) : Fin 6 → ℕ :=
  ![bit b 703, bit b 701, bit b 1369, bit b 35, bit b 1404, bit b 0]

theorem degree_sum {p : Poly} {d : Exps} {n : ℕ} (hp : p.IsHomogeneous n) (hd : d ∈ p.support) :
    n = d 0 + d 1 + d 2 + d 3 + d 4 + d 5 := by
  have h := hp.degree_eq_sum_deg_support hd
  rw [show (∑ i ∈ d.support, d i) = ∑ i, d i from
    Finsupp.sum_fintype d (fun _ x => x) (fun _ => rfl)] at h
  simpa [Fin.sum_univ_succ, ← Nat.add_assoc] using h

theorem closed_iff (d : Exps) :
    displacement d = 0 ↔ d 0 = d 1 ∧ d 2 = d 3 ∧ d 4 = d 5 := by
  simp [displacement, funext_iff, Fin.forall_fin_succ, sub_eq_zero]

private theorem short {x y z : ℤ}
    (hh : x + 667*y + 702*z = 0)
    (hb : -72 ≤ x + y - z ∧ x + y - z ≤ 72)
    (hs : -72 ≤ -x + y - z ∧ -x + y - z ≤ 72)
    (he : (x+y-z)%2 = 0) : x=0 ∧ y=0 ∧ z=0 := by
  have h₁ : x + y - z = -37 * (18*y + 19*z) := by omega
  have h₂ : x + y - z = 0 := by
    generalize 18*y+19*z = k at h₁
    generalize x + y - z = j at h₁ hb he ⊢
    clear hs hh
    omega
  clear h₁ hb he
  have h₃ : 18*y + 19*z = 0 := by omega
  have h₄ : y + z = 0 := by
    have h₅ : -x+y-z = 74*(y+z) := by omega
    generalize y+z = k at h₅ ⊢
    generalize -x+y-z = j at h₅ hs
    clear hh h₂ h₃
    omega
  omega

set_option maxHeartbeats 600000 in
theorem origin {p : Poly} {d : Exps} {n : ℕ} (hp : p.IsHomogeneous n)
    (hd : d ∈ p.support) (hn : n ≤ 72) (he : n % 2 = 0) :
    position d = 702*n ↔ displacement d = 0 := by
  have hdeg := degree_sum hp hd
  rw [closed_iff, position]
  constructor
  · intro h
    have h' := short (x := (d 0:ℤ)-d 1) (y := (d 2:ℤ)-d 3) (z := (d 4:ℤ)-d 5)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_eq_zero, Nat.cast_inj] using h'
  · intro h; omega

theorem eval_position (p : Poly) (b : ℕ) :
    eval (values b) p = ∑ d ∈ p.support, p.coeff d * (2 ^ b) ^ position d := by
  rw [eval_eq']
  refine sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_six, position]
  change p.coeff d * (bit b 703 ^ d 0 * bit b 701 ^ d 1 * bit b 1369 ^ d 2 *
      bit b 35 ^ d 3 * bit b 1404 ^ d 4 * bit b 0 ^ d 5) = _
  simp only [bit, Nat.shiftLeft_eq, one_mul, mul_zero, pow_zero, one_pow, mul_one,
    ← pow_mul, ← pow_add]
  congr 2
  ring

theorem extract (p : Poly) (b k : ℕ) (hb : eval (fun _ => 1) p < 2 ^ b) :
    (eval (values b) p >>> (b*k)) % (2^b) =
      ∑ d ∈ p.support with position d = k, p.coeff d := by
  let s := insert k (p.support.image position)
  let c (i : ℕ) := ∑ d ∈ p.support with position d = i, p.coeff d
  have hc (i : ℕ) (_hi : i ∈ s) : c i < 2 ^ b := by
    rw [eval_eq'] at hb
    simp only [one_pow, prod_const_one, mul_one] at hb
    exact lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) hb
  have he : eval (values b) p = ∑ i ∈ s, c i * (2^b)^i := by
    rw [eval_position, ← sum_fiberwise_of_maps_to (s := p.support) (t := s) (g := position)
      (fun d hd => mem_insert_of_mem (mem_image_of_mem _ hd)) (fun d => p.coeff d * (2^b)^position d)]
    refine sum_congr rfl fun i hi => ?_
    unfold c
    rw [sum_mul]
    exact sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]
  rw [he, Nat.shiftRight_eq_div_pow, pow_mul]
  exact Ising3D.sum_mul_pow_div_pow_mod_of_injOn s id c (2^b) hc
    (fun _ _ _ _ e => e) k (mem_insert_self _ _)

theorem ct_formula (p : Poly) :
    (expand p).coeff 0 = ↑(∑ d ∈ p.support with displacement d = 0, p.coeff d) := by
  change (eval₂ (Nat.castRingHom Phase) (fun i => AddMonoidAlgebra.single (rays i) 1) p).coeff 0 = _
  rw [eval₂_eq', AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_filter, Nat.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  have hr : d 0 • rays 0 + d 1 • rays 1 + d 2 • rays 2 + d 3 • rays 3 +
      d 4 • rays 4 + d 5 • rays 5 = displacement d := by
    ext i
    fin_cases i <;> simp [rays, displacement, sub_eq_add_neg]
  have hcast : (Nat.castRingHom Phase) (p.coeff d) =
      AddMonoidAlgebra.single 0 (p.coeff d : ℤ) := AddMonoidAlgebra.natCast_def _
  simp only [Fin.prod_univ_six, hcast,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, hr,
    zero_add, mul_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split <;> simp

theorem read_digit {p : Poly} {b n : ℕ} (hp : p.IsHomogeneous n)
    (hn : n ≤ 72) (hb : eval (fun _ => 1) p < 2 ^ b) :
    (expand p).coeff 0 = ↑(if n%2 = 1 then 0 else
      (eval (values b) p >>> (b * (702*n))) % 2^b) := by
  rw [ct_formula]
  split
  · rename_i h
    have he : (p.support.filter fun d => displacement d = 0) = ∅ := by
      ext d
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hd,hz⟩
      have hh := degree_sum hp hd
      rw [closed_iff] at hz
      omega
    simp [he]
  · rw [extract _ _ _ hb]
    have hf : (p.support.filter fun d => displacement d = 0) =
        (p.support.filter fun d => position d = 702*n) := by
      exact filter_congr fun _ hd => (origin hp hd hn (by omega)).symm
    rw [hf]

end Turns.ReversalNorm
