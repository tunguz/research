import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Eliminating the scale and multiplier of reciprocal spinor turns

The five inputs here are normalized half-traces. The matching equations use
`n [t^n] F₃ / 12`. Their reduction works even if the eighth or higher trace
vanishes, and retains the nonvanishing conditions needed to reverse it.
-/

noncomputable section

namespace Turns.Reciprocal

/-- Half-traces at orders 4, 6, 8, 10 and 12 on a normalized chart. -/
structure Chart (R : Type*) where
  h4 : R
  h6 : R
  h8 : R
  h10 : R
  h12 : R

namespace Chart

/-- The two affine charts cover every case allowed by the quartic equation. -/
theorem cover {a b c l : ℂ} (h : -l * (4 * (b^4 - 6*b^2*c^2 + c^4)) = 1) :
    ∃ ρ x : ℂ, ρ ≠ 0 ∧ a = ρ * x ∧
      ((b = ρ ∧ ∃ y, c = ρ * y) ∨ (b = 0 ∧ c = ρ)) := by
  by_cases hb : b = 0
  · have hc : c ≠ 0 := by
      intro hc
      simp [hb, hc] at h
    exact ⟨c, a/c, hc, (mul_div_cancel₀ a hc).symm, Or.inr ⟨hb, rfl⟩⟩
  · exact ⟨b, a/b, hb, (mul_div_cancel₀ a hb).symm,
      Or.inl ⟨rfl, c/b, (mul_div_cancel₀ c hb).symm⟩⟩

theorem reversal_zero {d l H : ℂ} (h₂ : -6 * l * d^2 = 0) (h₄ : -l * H = 1) :
    d = 0 := by
  have hl : l ≠ 0 := by
    intro hl
    simp [hl] at h₄
  exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp h₂ |>.resolve_left (mul_ne_zero (by norm_num) hl))

section Equations

variable {R : Type*} [CommRing R]

def G8 (h : Chart R) := 11^2 * h.h4 * h.h8 - 125 * h.h6^2
def G10 (h : Chart R) := 11^3 * h.h4^2 * h.h10 - 1650 * h.h6^3
def G12 (h : Chart R) := 11^4 * h.h4^3 * h.h12 - 24044 * h.h6^4
def U (h : Chart R) := 121 * h.h4^3 + 4 * h.h6^2

end Equations

/-- Orders 4 through 8 are always included. Use `n = 8, 10, 12`. -/
def Matches (h : Chart ℂ) (ρ l : ℂ) (n : ℕ) : Prop :=
  -l * ρ^4 * h.h4 = 1 ∧ -l * ρ^6 * h.h6 = 11 ∧ -l * ρ^8 * h.h8 = 125 ∧
  (10 ≤ n → -l * ρ^10 * h.h10 = 1650) ∧ (12 ≤ n → -l * ρ^12 * h.h12 = 24044)

def Reduced (h : Chart ℂ) (n : ℕ) : Prop :=
  h.h4 ≠ 0 ∧ h.h6 ≠ 0 ∧ h.G8 = 0 ∧ (10 ≤ n → h.G10 = 0) ∧ (12 ≤ n → h.G12 = 0)

variable {h : Chart ℂ} {ρ l : ℂ} {n : ℕ}

/-- Orders 4 and 6 determine the squared scale and the multiplier. -/
theorem scale_iff :
    (-l * ρ^4 * h.h4 = 1 ∧ -l * ρ^6 * h.h6 = 11) ↔
      h.h4 ≠ 0 ∧ h.h6 ≠ 0 ∧ ρ^2 = 11 * h.h4 / h.h6 ∧
      l = -h.h6^2 / (121 * h.h4^3) := by
  constructor
  · rintro ⟨hp, hq⟩
    have p : h.h4 ≠ 0 := by intro he; simp [he] at hp
    have q : h.h6 ≠ 0 := by intro he; norm_num [he] at hq
    have e : ρ^2 * h.h6 = 11 * h.h4 := by
      linear_combination h.h4 * hq - ρ^2 * h.h6 * hp
    refine ⟨p, q, (eq_div_iff q).mpr e, (eq_div_iff (by simp [p])).mpr ?_⟩
    calc
      _ = l * h.h4 * (11 * h.h4)^2 := by ring
      _ = _ := by rw [← e]; linear_combination -h.h6^2 * hp
  · rintro ⟨p, q, e, rfl⟩
    rw [show ρ^4 = (ρ^2)^2 by ring, show ρ^6 = (ρ^2)^3 by ring, e]
    constructor <;> field_simp <;> ring

private theorem next_order (p q r z : ℂ) (k : ℕ) (hq : q ≠ 0)
    (a : -l * ρ^4 * p = 1) (b : ρ^2 = 11*p/q) :
    (-l * ρ^(6+2*k) * r = z) ↔ 11^(k+1) * p^k * r - z * q^(k+1) = 0 := by
  have e : -l * ρ^(6+2*k) * r * q^(k+1) = 11^(k+1) * p^k * r := by
    calc
      _ = -l * ρ^4 * (ρ^2 * q)^(k+1) * r := by ring
      _ = _ := by
        rw [(eq_div_iff hq).mp b, mul_pow, pow_succ p]
        linear_combination 11^(k+1) * p^k * r * a
  rw [sub_eq_zero, ← e, mul_left_inj' (pow_ne_zero _ hq)]

theorem matches_iff :
    h.Matches ρ l n ↔ h.Reduced n ∧ ρ^2 = 11 * h.h4 / h.h6 ∧
      l = -h.h6^2 / (121 * h.h4^3) := by
  constructor
  · rintro ⟨a, b, c, d, e⟩
    obtain ⟨p, q, s, t⟩ := (scale_iff (h := h) (ρ := ρ) (l := l)).mp ⟨a,b⟩
    refine ⟨⟨p, q, ?_, fun hn => ?_, fun hn => ?_⟩, s, t⟩
    · simpa only [G8, pow_one] using (next_order _ _ h.h8 125 1 q a s).mp c
    · exact (next_order _ _ h.h10 1650 2 q a s).mp (d hn)
    · exact (next_order _ _ h.h12 24044 3 q a s).mp (e hn)
  · rintro ⟨⟨p, q, c, d, e⟩, s, t⟩
    obtain ⟨a, b⟩ := (scale_iff (h := h) (ρ := ρ) (l := l)).mpr ⟨p, q, s, t⟩
    refine ⟨a, b, ?_, fun hn => ?_, fun hn => ?_⟩
    · apply (next_order _ _ h.h8 125 1 q a s).mpr
      simpa only [pow_one, G8] using c
    · exact (next_order _ _ h.h10 1650 2 q a s).mpr (d hn)
    · exact (next_order _ _ h.h12 24044 3 q a s).mpr (e hn)

theorem exists_match_iff : (∃ ρ l, h.Matches ρ l n) ↔ h.Reduced n := by
  constructor
  · rintro ⟨ρ, l, hfit⟩
    exact (matches_iff.mp hfit).1
  · intro hr
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (11 * h.h4 / h.h6) zero_lt_two
    exact ⟨ρ, _, matches_iff.mpr ⟨hr, hρ, rfl⟩⟩

theorem exists_quarter_match_iff :
    (∃ ρ, h.Matches ρ (1/4) n) ↔ h.Reduced n ∧ h.U = 0 := by
  have e (p : h.h4 ≠ 0) : (1:ℂ)/4 = -h.h6^2 / (121 * h.h4^3) ↔ h.U = 0 := by
    rw [div_eq_div_iff (by norm_num) (by simp [p])]
    simp [U, ← eq_neg_iff_add_eq_zero, mul_comm]
  constructor
  · rintro ⟨ρ, hfit⟩
    obtain ⟨hr, _, hl⟩ := matches_iff.mp hfit
    exact ⟨hr, (e hr.1).mp hl⟩
  · rintro ⟨hr, hu⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (11 * h.h4 / h.h6) zero_lt_two
    exact ⟨ρ, matches_iff.mpr ⟨hr, hρ, (e hr.1).mpr hu⟩⟩

/-- Specialization of the walk polynomials at `(a,b,c) = (x,0,1)`. -/
def axis (x : ℂ) : Chart ℂ where
  h4 := 4
  h6 := 12*x^2 + 32
  h8 := 24*x^4 + 176*x^2 + 384*x + 180
  h10 := 40*x^6 + 560*x^4 + 1920*x^3 + 4320*x^2 + 4320*x + 3600
  h12 := 60*x^8 + 1360*x^6 + 5760*x^5 + 23820*x^4 + 49536*x^3 +
    87168*x^2 + 87552*x + 36544

/-- Integer Bézout coefficients for the two obstructions on the exceptional chart. -/
theorem axis_bezout (x : ℂ) :
    (6127348175453552856160*x^5 + 2734158106001243600800*x^4 +
      35837242343042411597040*x^3 - 97253614459719073284720*x^2 -
      101781699770536897222320*x - 271198532203956569263920) * (axis x).G8 +
    (-19564756097999100429*x^3 - 8730226346786941395*x^2 -
      41072482181318949121*x + 512737686959180757281) * (axis x).G10 =
      22673647341476094976848000000 := by
  simp only [axis, G8, G10]
  ring

theorem axis_quarter_bezout (x : ℂ) :
    (-2153952*x^3 + 1023300*x^2 - 11297664*x - 42540) * (axis x).G8 +
    (-23872968*x^3 + 11341575*x^2 - 38339712*x + 653263927) * (axis x).U =
      7736383930880 := by
  simp only [axis, G8, U]
  ring

theorem axis_excluded (x ρ l : ℂ) (hn : 10 ≤ n) : ¬ (axis x).Matches ρ l n := by
  intro hm
  obtain ⟨_, _, h8, h10, _⟩ := (matches_iff.mp hm).1
  have hbez := axis_bezout x
  rw [h8, h10 hn] at hbez
  norm_num at hbez

theorem axis_quarter_excluded (x ρ : ℂ) : ¬ (axis x).Matches ρ (1/4) n := by
  intro hm
  obtain ⟨⟨_, _, h8, _, _⟩, hu⟩ := exists_quarter_match_iff.mp ⟨ρ, hm⟩
  have hbez := axis_quarter_bezout x
  rw [h8, hu] at hbez
  norm_num at hbez

section Resultants

open Polynomial

/-- Evaluate at the normalized point `(x,1,y)`, with outer variable `x`. -/
def value (x y : ℂ) : ℂ[X][X] →+* ℂ := eval₂RingHom (evalRingHom y) x

def specialize (w : Chart ℂ[X][X]) (x y : ℂ) : Chart ℂ :=
  ⟨value x y w.h4, value x y w.h6, value x y w.h8, value x y w.h10, value x y w.h12⟩

/-- Evaluated by the resultant's Bézout identity. The degrees of the
specialized polynomials may drop. -/
theorem resultant_vanishes {f g : ℂ[X][X]} {x y : ℂ}
    (hd : f.natDegree ≠ 0)
    (hf : value x y f = 0) (hg : value x y g = 0) :
    eval y (f.resultant g) = 0 := by
  obtain ⟨p,q,_,_,hc⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hd)
  have e := congrArg (value x y) hc
  rw [map_add, map_mul, map_mul, hf, hg, zero_mul, zero_mul, add_zero] at e
  exact (eval₂_C _ _).symm.trans e.symm

/-- A gcd dividing a power of `K` suffices, so there is no dependence on
a convention for the leading unit in the gcd. -/
theorem resultant_obstruction {f g j : ℂ[X][X]} {K : ℂ[X]} {x y : ℂ} {m : ℕ}
    (hd : f.natDegree ≠ 0) (hc : gcd (f.resultant g) (f.resultant j) ∣ K^m)
    (hf : value x y f = 0) (hg : value x y g = 0) (hj : value x y j = 0) :
    eval y K = 0 := by
  have e₁ := dvd_iff_isRoot.mpr (show IsRoot (f.resultant g) y from
    resultant_vanishes hd hf hg)
  have e₂ := dvd_iff_isRoot.mpr (show IsRoot (f.resultant j) y from
    resultant_vanishes hd hf hj)
  have e : eval y (K^m) = 0 := dvd_iff_isRoot.mp ((dvd_gcd e₁ e₂).trans hc)
  rw [eval_pow] at e
  exact eq_zero_of_pow_eq_zero e

/-- The quartic required to survive at a match, divided by four. -/
def K : ℂ[X] := X^4 - 6*X^2 + 1

/-- The two univariate divisibility checks remaining on the `b = 1` chart. -/
def FreeCertificate (w : Chart ℂ[X][X]) : Prop :=
  gcd (w.G8.resultant w.G10) (w.G8.resultant w.G12) ∣ K^12

def QuarterCertificate (w : Chart ℂ[X][X]) : Prop :=
  gcd (w.G8.resultant w.G10) (w.G8.resultant w.U) ∣ K^8

variable {w : Chart ℂ[X][X]} {x y : ℂ}

private theorem K_nonzero (hp : w.h4 = C (4*K)) (hne : (w.specialize x y).h4 ≠ 0) :
    eval y K ≠ 0 := by
  intro he
  apply hne
  change eval₂ (evalRingHom y) x w.h4 = 0
  rw [hp, eval₂_C]
  change eval y (4*K) = 0
  rw [eval_mul, he, mul_zero]

theorem free_excluded (hp : w.h4 = C (4*K)) (hd : w.G8.natDegree ≠ 0)
    (hc : w.FreeCertificate) : ¬ (w.specialize x y).Matches ρ l 12 := by
  intro hf
  obtain ⟨p, _, h8, h10, h12⟩ := (matches_iff.mp hf).1
  apply K_nonzero hp p
  apply resultant_obstruction (x := x) hd hc
  · simpa [G8, specialize, map_ofNat] using h8
  · simpa [G10, specialize, map_ofNat] using h10 (by decide)
  · simpa [G12, specialize, map_ofNat] using h12 le_rfl

theorem quarter_excluded (hp : w.h4 = C (4*K)) (hd : w.G8.natDegree ≠ 0)
    (hc : w.QuarterCertificate) : ¬ (w.specialize x y).Matches ρ (1/4) 10 := by
  intro hf
  obtain ⟨⟨p, _, h8, h10, _⟩, hu⟩ := exists_quarter_match_iff.mp ⟨ρ, hf⟩
  apply K_nonzero hp p
  apply resultant_obstruction (x := x) hd hc
  · simpa [G8, specialize, map_ofNat] using h8
  · simpa [G10, specialize, map_ofNat] using h10 le_rfl
  · simpa [U, specialize, map_ofNat] using hu

end Resultants

/-- The explicit homogeneous list from the reciprocal walk calculation
(`research/directional_turns/spin.py`). The following theorems treat this
list as input and do not assume its correctness for the walk model. -/
def traces {R : Type*} [CommRing R] (a b c : R) : Chart R where
  h4 := 4*(b^4 - 6*b^2*c^2 + c^4)
  h6 := a^2*(12*b^4 - 72*b^2*c^2 + 12*c^4) +
    32*b^6 - 48*b^4*c^2 - 224*b^3*c^3 - 48*b^2*c^4 + 32*c^6
  h8 := a^4*(24*b^4 - 144*b^2*c^2 + 24*c^4) +
    a^2*(176*b^6 - 304*b^4*c^2 - 896*b^3*c^3 - 304*b^2*c^4 + 176*c^6) +
    a*(384*b^7 - 768*b^5*c^2 - 640*b^4*c^3 - 640*b^3*c^4 - 768*b^2*c^5 + 384*c^7) +
    180*b^8 - 560*b^6*c^2 + 568*b^4*c^4 - 560*b^2*c^6 + 180*c^8
  h10 := a^6*(40*b^4 - 240*b^2*c^2 + 40*c^4) +
    a^4*(560*b^6 - 1040*b^4*c^2 - 2240*b^3*c^3 - 1040*b^2*c^4 + 560*c^6) +
    a^3*(1920*b^7 - 3840*b^5*c^2 - 3200*b^4*c^3 - 3200*b^3*c^4 - 3840*b^2*c^5 + 1920*c^7) +
    a^2*(4320*b^8 - 8320*b^6*c^2 - 4800*b^5*c^3 + 1600*b^4*c^4 - 4800*b^3*c^5 - 8320*b^2*c^6 +
      4320*c^8) +
    a*(4320*b^9 - 8800*b^7*c^2 - 4640*b^6*c^3 + 2720*b^5*c^4 + 2720*b^4*c^5 - 4640*b^3*c^6 -
      8800*b^2*c^7 + 4320*c^9) +
    3600*b^10 - 7200*b^8*c^2 - 5920*b^7*c^3 + 3920*b^6*c^4 + 13760*b^5*c^5 + 3920*b^4*c^6 -
      5920*b^3*c^7 - 7200*b^2*c^8 + 3600*c^10
  h12 := a^8*(60*b^4 - 360*b^2*c^2 + 60*c^4) +
    a^6*(1360*b^6 - 2640*b^4*c^2 - 4480*b^3*c^3 - 2640*b^2*c^4 + 1360*c^6) +
    a^5*(5760*b^7 - 11520*b^5*c^2 - 9600*b^4*c^3 - 9600*b^3*c^4 - 11520*b^2*c^5 + 5760*c^7) +
    a^4*(23820*b^8 - 42576*b^6*c^2 - 28800*b^5*c^3 + 840*b^4*c^4 - 28800*b^3*c^5 - 42576*b^2*c^6 +
      23820*c^8) +
    a^3*(49536*b^9 - 86784*b^7*c^2 - 51584*b^6*c^3 + 2304*b^5*c^4 + 2304*b^4*c^5 - 51584*b^3*c^6 -
      86784*b^2*c^7 + 49536*c^9) +
    a^2*(87168*b^10 - 154848*b^8*c^2 - 105024*b^7*c^3 + 36576*b^6*c^4 + 124800*b^5*c^5 +
      36576*b^4*c^6 - 105024*b^3*c^7 - 154848*b^2*c^8 + 87168*c^10) +
    a*(87552*b^11 - 162432*b^9*c^2 - 97536*b^8*c^3 + 49920*b^7*c^4 + 104064*b^6*c^5 +
      104064*b^5*c^6 + 49920*b^4*c^7 - 97536*b^3*c^8 - 162432*b^2*c^9 + 87552*c^11) +
    36544*b^12 - 71040*b^10*c^2 - 47872*b^9*c^3 + 33024*b^8*c^4 + 47616*b^7*c^5 + 58752*b^6*c^6 +
      47616*b^5*c^7 + 33024*b^4*c^8 - 47872*b^3*c^9 - 71040*b^2*c^10 + 36544*c^12

def scale (w : Chart ℂ) (t : ℂ) : Chart ℂ :=
  ⟨t^4*w.h4, t^6*w.h6, t^8*w.h8, t^10*w.h10, t^12*w.h12⟩

set_option maxHeartbeats 1000000 in
theorem traces_scale (a b c t : ℂ) :
    traces (t*a) (t*b) (t*c) = (traces a b c).scale t := by
  simp only [traces, scale, Chart.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem scale_matches (w : Chart ℂ) :
    (w.scale ρ).Matches 1 l n ↔ w.Matches ρ l n := by
  simp only [Matches, scale, one_pow, mul_one, mul_assoc]

theorem traces_axis (x : ℂ) : traces x 0 1 = axis x := by
  simp [traces, axis]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

section Concrete

open Polynomial

def plane : Chart ℂ[X][X] := traces X 1 (C X)

@[simp] theorem value_X (x y : ℂ) : value x y X = x :=
  eval₂_X (evalRingHom y) x

@[simp] theorem value_C_X (x y : ℂ) : value x y (C X) = y := by
  change eval₂ (evalRingHom y) x (C X) = y
  rw [eval₂_C]
  exact eval_X

set_option maxHeartbeats 800000 in
theorem specialize_plane (x y : ℂ) : plane.specialize x y = traces x 1 y := by
  simp [specialize, plane, traces, map_ofNat]

theorem plane_h4 : plane.h4 = C (4*K) := by
  simp [plane, traces, K, map_ofNat]
  ring

theorem plane_degree : plane.G8.natDegree ≠ 0 := by
  intro h
  have he : value 0 0 plane.G8 = value 1 0 plane.G8 := by
    rw [eq_C_of_natDegree_eq_zero h]
    exact (eval₂_C (evalRingHom 0) 0).trans (eval₂_C (evalRingHom 0) 1).symm
  have he' : (plane.specialize 0 0).G8 = (plane.specialize 1 0).G8 := by
    simpa [specialize, G8, map_ofNat] using he
  rw [specialize_plane, specialize_plane] at he'
  norm_num [G8, traces] at he'

theorem split_match {a b c : ℂ} (hm : (traces a b c).Matches 1 l n) :
    (∃ ρ x y, (plane.specialize x y).Matches ρ l n) ∨
    (∃ ρ x, (axis x).Matches ρ l n) := by
  have h4 : -l * (4 * (b^4 - 6*b^2*c^2 + c^4)) = 1 := by
    simpa only [one_pow, mul_one, traces] using hm.1
  obtain ⟨t, x, _, rfl, hbc⟩ := cover (a := a) h4
  rcases hbc with ⟨rfl, y, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨b,x,y,?_⟩
    rw [specialize_plane, ← scale_matches, ← traces_scale, mul_one]
    exact hm
  · right
    refine ⟨c,x,?_⟩
    rw [← traces_axis, ← scale_matches, ← traces_scale, mul_zero, mul_one]
    exact hm

/-- For the displayed trace polynomials, the free-multiplier obstruction
requires only the indicated gcd divisibility in `ℂ[Y]`. -/
theorem no_match_through_twelve (hc : plane.FreeCertificate) (a b c l : ℂ) :
    ¬ (traces a b c).Matches 1 l 12 := by
  intro hm
  rcases split_match hm with ⟨t, x, y, hf⟩ | ⟨t, x, hf⟩
  · exact free_excluded plane_h4 plane_degree hc hf
  · exact axis_excluded x t l (by decide) hf

/-- With multiplier `1/4` the other gcd check suffices already at order ten. -/
theorem no_quarter_match_through_ten (hc : plane.QuarterCertificate) (a b c : ℂ) :
    ¬ (traces a b c).Matches 1 (1/4) 10 := by
  intro hm
  rcases split_match hm with ⟨t, x, y, hf⟩ | ⟨t, x, hf⟩
  · exact quarter_excluded plane_h4 plane_degree hc hf
  · exact axis_quarter_excluded x t hf

end Concrete
end Chart
end Turns.Reciprocal
