import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- EFFECTIVE_BAND.md §3. Here c = 2γ, X = log(G/m), h = U₀ - U.
The equations yielding the Lipschitz, energy and zero estimates are external.
Integrating the full fourth power lower bound sharpens the cell estimate. -/
open Set MeasureTheory intervalIntegral
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Passage

structure Data where
  X : ℝ → ℝ
  h : ℝ → ℝ
  p : ℝ → ℝ
  v : ℝ → ℝ
  r : ℝ → ℝ
  c : ℝ
  hc : 0 ≤ c

variable (D : Data)

def energy (s : ℝ) :=
  min ((D.X s)^2 + (D.h s)^2) 1 + (D.p s)^2 + (D.v s)^2 + ((D.r s)^2 - D.c^2)^2

def Near (ε s : ℝ) : Prop :=
  |D.X s| < ε ∧ |D.h s| < ε ∧ |D.p s| < ε ∧ |D.v s| < ε ∧ |(|D.r s| - D.c)| < ε

structure Controlled (a b : ℝ) : Prop where
  X : LipschitzOnWith 40 D.X (Icc a b)
  h : LipschitzOnWith 40 D.h (Icc a b)
  p : LipschitzOnWith 40 D.p (Icc a b)
  v : LipschitzOnWith 40 D.v (Icc a b)
  r : LipschitzOnWith 40 D.r (Icc a b)

theorem energy_nonneg (s : ℝ) : 0 ≤ energy D s := by
  unfold energy
  positivity

private theorem quartic {t y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : t ≤ |y|) :
    t^4 ≤ y^2 := by
  have h : t^2 ≤ y^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ht])
  have h' : t^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg t)]

/-- A bad point controls the complete energy, including when r changes sign. -/
theorem energy_lower {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (bad : ¬ Near D t s) :
    t^4 ≤ energy D s := by
  have z : 0 ≤ min ((D.X s)^2 + (D.h s)^2) 1 := by positivity
  have o : t^4 ≤ 1 := by simpa using quartic ht ht' (y := 1) (by simpa)
  unfold Near at bad
  unfold energy
  by_cases hx : |D.X s| < t
  case neg =>
    have h := le_min ((quartic ht ht' (le_of_not_gt hx)).trans
      (le_add_of_nonneg_right (sq_nonneg (D.h s)))) o
    linarith [sq_nonneg (D.p s),sq_nonneg (D.v s),sq_nonneg ((D.r s)^2 - D.c^2)]
  by_cases hh : |D.h s| < t
  case neg =>
    have h := le_min ((quartic ht ht' (le_of_not_gt hh)).trans
      (le_add_of_nonneg_left (sq_nonneg (D.X s)))) o
    linarith [sq_nonneg (D.p s),sq_nonneg (D.v s),sq_nonneg ((D.r s)^2 - D.c^2)]
  by_cases hp : |D.p s| < t
  case neg =>
    linarith [quartic ht ht' (le_of_not_gt hp),sq_nonneg (D.v s),
      sq_nonneg ((D.r s)^2 - D.c^2)]
  by_cases hv : |D.v s| < t
  case neg =>
    linarith [quartic ht ht' (le_of_not_gt hv),sq_nonneg (D.p s),
      sq_nonneg ((D.r s)^2 - D.c^2)]
  have hr : t ≤ |(|D.r s| - D.c)| := le_of_not_gt fun h => bad ⟨hx,hh,hp,hv,h⟩
  have he : t ≤ |D.r s| + D.c := hr.trans (abs_le.mpr (by
    constructor <;> linarith [D.hc,abs_nonneg (D.r s)]))
  have h : t^2 ≤ |(D.r s)^2 - D.c^2| := by
    rw [← sq_abs (D.r s),sq_sub_sq,abs_mul,abs_of_nonneg (ht.trans he),sq]
    exact mul_le_mul he hr ht (ht.trans he)
  have h' : (t^2)^2 ≤ ((D.r s)^2 - D.c^2)^2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (sq_nonneg _)])
  linarith [sq_nonneg (D.p s),sq_nonneg (D.v s)]

variable {D} {a b ε T x y : ℝ}

private theorem move {f : ℝ → ℝ} (h : LipschitzOnWith 40 f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ 40 * |x - y| := by
  simpa [Real.norm_eq_abs] using h.norm_sub_le hx hy

theorem persist (H : Controlled D a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (bad : ¬ Near D ε x) : ¬ Near D (ε - 40*|x-y|) y := by
  rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
  have aux {u v : ℝ} (h : |u-v| ≤ 40*|x-y|) (hv : |v| < ε - 40*|x-y|) :
      |u| < ε := by linarith [abs_sub_abs_le_abs_sub u v]
  apply bad
  refine ⟨aux (move H.X hx hy) h₁,aux (move H.h hx hy) h₂,aux (move H.p hx hy) h₃,
    aux (move H.v hx hy) h₄,aux ?_ h₅⟩
  rw [sub_sub_sub_cancel_right]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (move H.r hx hy)

private theorem integ (H : Controlled D a b) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    IntervalIntegrable (energy D) volume x y := by
  apply ContinuousOn.intervalIntegrable_of_Icc hxy
  have h : ContinuousOn (energy D) (Icc a b) := by
    have h₀ := H.X.continuousOn
    have h₁ := H.h.continuousOn
    have h₂ := H.p.continuousOn
    have h₃ := H.v.continuousOn
    have h₄ := H.r.continuousOn
    unfold energy
    fun_prop
  exact h.mono (Icc_subset_Icc hx hy)

private theorem ramp (H : Controlled D a b) (hx : x ∈ Icc a b)
    (hu : ε ≤ 1) (bad : ¬ Near D ε x)
    {l u d : ℝ} (hd : d ≠ 0) (hl : a ≤ l) (h : l ≤ u) (hr : u ≤ b)
    (hramp : ∀ z ∈ Icc l u, 0 ≤ ε + d*(z-x) ∧ ε + d*(z-x) = ε - 40*|x-z|) :
    (ε + d*(u-x))^5/(5*d) - (ε + d*(l-x))^5/(5*d) ≤ ∫ z in l..u, energy D z := by
  let P := fun z => (ε + d*(z-x))^5/(5*d)
  let f := fun z => (ε + d*(z-x))^4
  have he : ∀ z ∈ uIcc l u, HasDerivAt P (f z) z := by
    intro z _
    have hh := (((((hasDerivAt_id' z).sub_const x).const_mul d).const_add ε).fun_pow 5).div_const (5*d)
    convert hh using 1
    dsimp [f]
    norm_num
    field_simp
  have hi : IntervalIntegrable f volume l u := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have eq := integral_eq_sub_of_hasDerivAt he hi
  change P u - P l ≤ _
  rw [← eq]
  apply integral_mono_on h hi (integ H hl h hr)
  intro z hz
  obtain ⟨h₁,h₂⟩ := hramp z hz
  have hp := persist H hx (Icc_subset_Icc hl hr hz) bad
  rw [← h₂] at hp
  exact energy_lower D h₁ (by linarith [abs_nonneg (x-z)]) hp

private theorem enlarge {l u : ℝ} (H : Controlled D a b) (ha : a ≤ l)
    (hl : l ≤ x) (h : x ≤ y) (hr : y ≤ u) (hb : u ≤ b) :
    (∫ z in x..y, energy D z) ≤ ∫ z in l..u, energy D z := by
  refine integral_mono_interval hl h hr ?_ (integ H ha (hl.trans (h.trans hr)) hb)
  exact Filter.Eventually.of_forall (energy_nonneg D)

/-- Failed cells cost at least ε⁵/200 by integrating to the longer side. -/
theorem cellCost (H : Controlled D a b) (ht : 1 ≤ T)
    (he : 0 < ε) (hu : ε ≤ 1) (ha : a ≤ y) (hb : y + T ≤ b)
    (hx : x ∈ Icc y (y+T)) (bad : ¬ Near D ε x) :
    ε^5/200 ≤ ∫ z in y..y+T, energy D z := by
  have hx' := Icc_subset_Icc ha hb hx
  by_cases hr : x + ε/40 ≤ y + T
  · have h := ramp H hx' hu bad (d := -40) (by norm_num)
      hx'.1 (by linarith : x ≤ x + ε/40) (hr.trans hb) (by
        intro z hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.1)]
        constructor <;> linarith [hz.2])
    refine le_trans ?_ (enlarge H ha hx.1 (by linarith : x ≤ x + ε/40) hr hb)
    convert h using 1
    ring
  · have hl : y ≤ x - ε/40 := by linarith
    have h := ramp H hx' hu bad (d := 40) (by norm_num)
      (ha.trans hl) (by linarith : x - ε/40 ≤ x) hx'.2 (by
        intro z hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
        constructor <;> linarith [hz.1])
    refine le_trans ?_ (enlarge H ha hl (by linarith : x - ε/40 ≤ x) hx.2 hb)
    convert h using 1
    ring

private theorem countCells (H : Controlled D a b) (ht : 1 ≤ T)
    (he : 0 < ε) (hu : ε ≤ 1)
    (fail : ∀ y, a ≤ y → y + T ≤ b → ∃ x ∈ Icc y (y+T), ¬ Near D ε x)
    (k : ℕ) (hk : a + k*T ≤ b) :
    k * (ε^5/200) ≤ ∫ z in a..a+k*T, energy D z := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    rw [add_mul,one_mul,← add_assoc] at hk
    have hl : a ≤ a+k*T := by
      have h : 0 < T := by linarith
      exact le_add_of_nonneg_right (by positivity)
    have hr : a+k*T ≤ b := by linarith
    have h : a+k*T ≤ a+k*T+T := by linarith
    obtain ⟨x,hx,hf⟩ := fail _ hl hk
    have hi := add_le_add (ih hr) (cellCost H ht he hu hl hk hx hf)
    rw [integral_add_adjacent_intervals (integ H le_rfl hl hr) (integ H hl h hk)] at hi
    rw [add_mul,one_mul,add_mul,one_mul,← add_assoc]
    exact hi

/-- Spacing for the zeros retained in the interval, with up to 2200 omitted. -/
def Spacing (n : ℕ) (a b : ℝ) : Prop :=
  ∃ (m : ℕ) (z : ℕ → ℝ), n ≤ m + 2200 ∧
    (∀ i < m, z i ∈ Icc a b) ∧ (∀ i, i+1 < m → z i + 3/4 ≤ z (i+1))

theorem lengthBound {n : ℕ} (hab : a ≤ b) (hz : Spacing n a b) :
    (n : ℝ) ≤ 2201 + 4/3*(b-a) := by
  obtain ⟨m,z,hn,hi,hg⟩ := hz
  have h : (n : ℝ) ≤ m + 2200 := by exact_mod_cast hn
  cases m with
  | zero => simp only [Nat.cast_zero] at h; linarith
  | succ k =>
    have hstep (j : ℕ) (hj : j ≤ k) : a + j*(3/4) ≤ z j := by
      induction j with
      | zero => simpa using (hi 0 (Nat.succ_pos _)).1
      | succ j ih =>
        push_cast
        linarith [ih (Nat.le_of_succ_le hj),hg j (Nat.lt_succ_of_le hj)]
    push_cast at h
    linarith [hstep k le_rfl,(hi k (Nat.lt_succ_self k)).2]

private theorem force {n k : ℕ} (ht : 1 ≤ T) (he : 0 < ε) (hu : ε ≤ 1)
    (hn : 600000000000*T/ε^5 ≤ (n : ℝ))
    (hz : (n : ℝ) ≤ 2201 + 4/3*(b-a)) (hk : b-a < (k+1 : ℝ)*T)
    (cost : k*(ε^5/200) ≤ 2100000000) : False := by
  have ht' : 0 < T := by linarith
  have hu' : ε^5 ≤ 1 := by simpa using pow_le_pow_left₀ he.le hu 5
  have hm := (div_le_iff₀ (by positivity : 0 < ε^5)).mp hn
  have hl := mul_le_mul_of_nonneg_right hz (pow_nonneg he.le 5)
  have ha := mul_le_mul_of_nonneg_right hk.le (pow_nonneg he.le 5)
  have hb := mul_le_mul_of_nonneg_right cost ht'.le
  have hc := mul_le_mul_of_nonneg_right hu' ht'.le
  linarith

/-- If c ≥ ε, the nonzero orientation is the same over the whole passage. -/
theorem fixedSign (H : Controlled D a b) (ha : a ≤ y) (hb : y + T ≤ b)
    (near : ∀ x ∈ Icc y (y+T), Near D ε x) (hc : ε ≤ D.c) :
    (∀ x ∈ Icc y (y+T), 0 < D.r x) ∨ (∀ x ∈ Icc y (y+T), D.r x < 0) := by
  by_contra! h
  obtain ⟨⟨x,hx,h1⟩,⟨z,hz,h2⟩⟩ := h
  have hs := isPreconnected_Icc.intermediate_value hx hz
    (H.r.continuousOn.mono (Icc_subset_Icc ha hb))
  obtain ⟨w,hw,he⟩ := hs (show (0 : ℝ) ∈ Icc (D.r x) (D.r z) from ⟨h1,h2⟩)
  have hh := (near w hw).2.2.2.2
  rw [he,abs_zero,zero_sub,abs_neg,abs_of_nonneg D.hc] at hh
  exact (not_lt.mpr hc) hh

/-- Effective passage from the quantitative inputs of §§1–2. Every angular
constant is allowed. The conclusion concerns one long interval only. -/
theorem passage {n : ℕ} (hab : a ≤ b) (hz : Spacing n a b)
    (H : Controlled D a b) (bound : (∫ z in a..b, energy D z) ≤ 2100000000)
    (ht : 1 ≤ T) (he : 0 < ε) (hu : ε ≤ 1)
    (hn : 600000000000*T/ε^5 ≤ (n : ℝ)) :
    ∃ y, a ≤ y ∧ y + T ≤ b ∧ (∀ x ∈ Icc y (y+T), Near D ε x) ∧
      (ε ≤ D.c → (∀ x ∈ Icc y (y+T), 0 < D.r x) ∨
        (∀ x ∈ Icc y (y+T), D.r x < 0)) := by
  have good : ∃ y, a ≤ y ∧ y + T ≤ b ∧ ∀ x ∈ Icc y (y+T), Near D ε x := by
    by_contra! fail
    let k := ⌊(b-a)/T⌋₊
    have ht' : 0 < T := by linarith
    have h₁ : (k : ℝ)*T ≤ b-a :=
      (le_div_iff₀ ht').mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) ht'.le))
    have h₂ : b-a < (k+1 : ℝ)*T := (div_lt_iff₀ ht').mp (Nat.lt_floor_add_one _)
    have h₃ : a ≤ a + k*T := le_add_of_nonneg_right (by positivity)
    have h₄ : a + k*T ≤ b := by linarith
    apply force ht he hu hn (lengthBound hab hz) h₂
    exact (countCells H ht he hu fail k h₄).trans
      ((enlarge H le_rfl le_rfl h₃ h₄ le_rfl).trans bound)
  obtain ⟨y,ha,hb,hy⟩ := good
  exact ⟨y,ha,hb,hy,fixedSign H ha hb hy⟩

#print axioms energy_nonneg
#print axioms energy_lower
#print axioms persist
#print axioms cellCost
#print axioms lengthBound
#print axioms fixedSign
#print axioms passage

end PC3461.Projection.Passage
end
