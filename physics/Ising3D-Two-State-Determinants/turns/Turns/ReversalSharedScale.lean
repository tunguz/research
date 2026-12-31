import Turns.ReversalSharedRows
import Turns.ReversalWalkFourth
import Turns.ReversalSharedCoords
import Turns.ReversalPolesScale
import Turns.ReversalPolesInputs
import Turns.ReversalPolesVal

/-!
# A bounded-degree replacement for the second-scale limit

Normalize by the largest of x, b, r² and i. A pole in the new target scale
causes no problem. The eighteenth pressure coefficient is a unit, so an
integral eighteenth row then forces all earlier rows into the maximal ideal.
This avoids any appeal to a coefficient bound uniform in the walk length.
-/
noncomputable section
namespace Turns.Reversal.Shared
open Poles Matrix Walk IsUltrametricDist
variable {K : Type*} [NormedField K]

def P (θ D E r i : K) (k : ℕ) :=
  val θ⁻¹ (D*θ) r (E*θ) i (2*k+4)

structure Fits (P : ℕ → K) (y : K) (Q : ℚ) : Prop where
  four : P 0 = (Q : K)*y^2
  coeff : ∀ k, P k = P 0 * y^k * (Pressure.z (2*k+4) : K)

variable [IsUltrametricDist K]

structure Boundary (V : ℕ → integers K) (D E r i : integers K) : Prop where
  four : residue (V 0) = v4 (residue D) (residue E) (residue r^2) (residue i)
  six : residue (V 1) = (residue i)^3
  eight : residue (V 2) = v8 (residue D) (residue E) (residue r^2) (residue i)
  ten : residue (V 3) = v10 (residue D) (residue E) (residue r^2) (residue i)
  twelve : residue (V 4) = v12 (residue D) (residue E) (residue r^2) (residue i) ^ 3
  fourteen : residue (V 5) = v14 (residue D) (residue E) (residue r^2) (residue i)

def BoundaryData (K : Type*) [NormedField K] [IsUltrametricDist K] : Prop :=
  ∀ (θ : K), θ ≠ 0 → ‖θ‖ < 1 → ∀ D E r i : integers K,
    ∃ V : ℕ → integers K, Boundary V D E r i ∧
      ∀ k ≤ 7, (V k : K) = P θ D E r i k

variable [CharZero K]
private theorem rational_residue (h₃ : ‖(3 : K)‖ < 1) (v y : integers K) (Q : ℚ)
    (h : (v : K) = (Q : K)*(y : K)^2) (hy : residue y ≠ 0) (hv : residue v ≠ 0) :
    residue v = residue y ^ 2 ∨ residue v = -(residue y ^ 2) := by
  let _ := residue_char h₃
  have hu : ‖(y : K)‖ = 1 :=
    le_antisymm y.property (le_of_not_gt (fun he => hy ((valnorm_lt _).mpr he)))
  have hq : ‖(Q : K)‖ ≤ 1 := by
    have hn : ‖(v : K)‖ ≤ 1 := v.property
    rwa [h, norm_mul, norm_pow, hu, one_pow, mul_one] at hn
  obtain ⟨n,hn⟩ := rat_mod_nine h₃ Q hq
  have he : residue v = (n : ClosedResidue K) * (residue y)^2 := by
    rw [← map_intCast residue, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub, valnorm_lt]
    change ‖(integers K).subtype (v - n*y^2)‖ < 1
    simp only [map_sub, map_mul, map_intCast, map_pow, ValuationSubring.subtype_apply]
    rw [h, ← sub_mul, norm_mul, norm_pow, hu, one_pow, mul_one]
    exact hn.trans_lt (pow_lt_one₀ (norm_nonneg _) h₃ (by decide))
  have hr : (n : ClosedResidue K) = 0 ∨ (n : ClosedResidue K) = 1 ∨
      (n : ClosedResidue K) = -1 := by
    rw [← map_intCast (Residue.embed (ClosedResidue K))]
    have hn : (n : ZMod 3) = 0 ∨ (n : ZMod 3) = 1 ∨ (n : ZMod 3) = -1 := by
      exact (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1) _
    rcases hn with hn|hn|hn <;> simp [hn]
  rw [he]
  rcases hr with hr|hr|hr
  · exact False.elim (hv (by rw [he, hr, zero_mul]))
  · left; rw [hr, one_mul]
  · right; rw [hr, neg_one_mul]

omit [CharZero K] in
private theorem pole_small {P : ℕ → K} {y : K} {Q : ℚ}
    (h₃ : ‖(3 : K)‖ < 1) (h : Fits P y Q) (hy : 1 < ‖y‖)
    (h7 : ‖P 7‖ ≤ 1) (k : ℕ) (hk : k ≤ 5) : ‖P k‖ < 1 := by
  have hu : ‖(Pressure.z 18 : K)‖ = 1 := by
    rw [Pressure.z_eighteen]
    have he : ((100505204 : ℤ) : K) = (3 : K) * (33501735 : ℤ) + (-1 : K) := by norm_num
    have hm : ‖(3 : K) * (33501735 : ℤ)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _)).trans_lt h₃
    have hl : ‖(3 : K) * (33501735 : ℤ)‖ < ‖(-1 : K)‖ := by simpa using hm
    rw [he, norm_add_eq_max_of_norm_ne_norm hl.ne, max_eq_right hl.le, norm_neg, norm_one]
  rw [h.coeff 7, show 2*7+4 = 18 by decide, norm_mul, norm_mul, norm_pow, hu, mul_one] at h7
  rw [h.coeff k, norm_mul, norm_mul, norm_pow]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (norm_intCast_le_one K _))
  by_cases h0 : P 0 = 0
  · simp [h0]
  exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hy (by omega))
    (norm_pos_iff.mpr h0)).trans_le h7

private theorem boundary_rows {P : ℕ → K} {y : K} {Q : ℚ}
    (h₃ : ‖(3 : K)‖ < 1) (h : Fits P y Q)
    (V : ℕ → integers K) (hV : ∀ k ≤ 7, (V k : K) = P k) :
    ∃ y' : ClosedResidue K, (∀ k ≤ 5, residue (V k) =
      residue (V 0) * (Pressure.z (2*k+4) : ClosedResidue K) * y'^k) ∧
        (y' ≠ 0 → residue (V 0) ≠ 0 → residue (V 0) = y'^2 ∨ residue (V 0) = -y'^2) := by
  rcases le_or_gt ‖y‖ 1 with hy|hy
  · let Y : integers K := ⟨y,hy⟩
    refine ⟨residue Y, ?_, rational_residue h₃ (V 0) Y Q ((hV 0 (by decide)).trans h.four)⟩
    intro k hk
    rw [← map_intCast residue, ← map_pow, ← map_mul, ← map_mul]
    apply congrArg residue
    apply Subtype.ext
    change (V k : K) = (integers K).subtype (V 0 * (Pressure.z (2*k+4) : integers K) * Y^k)
    simp only [map_mul, map_pow, map_intCast, ValuationSubring.subtype_apply]
    rw [hV k (by omega), hV 0 (by decide), h.coeff k, mul_right_comm]
  · have hs (k : ℕ) (hk : k ≤ 5) : residue (V k) = 0 := by
      rw [valnorm_lt, hV k (by omega)]
      apply pole_small h₃ h hy _ k hk
      rw [← hV 7 (by decide)]
      exact (V 7).property
    exact ⟨0, fun k hk => by rw [hs k hk, hs 0 (by decide), zero_mul, zero_mul],
      fun h => False.elim (h rfl)⟩

/-- Reduction through order eighteen. There is no hypothesis on the size of
the multiplier or the scale of the target series. -/
theorem reduce {θ y : K} {Q : ℚ}
    (h₃ : ‖(3 : K)‖ < 1) (tables : BoundaryData K) (hθ : θ ≠ 0) (hθ1 : ‖θ‖ < 1)
    (D E r i : integers K) (h : Fits (P θ D E r i) y Q)
    (hmax : ‖(D : K)‖ = 1 ∨ ‖(E : K)‖ = 1 ∨ ‖(r : K)‖ = 1 ∨ ‖(i : K)‖ = 1) :
    ‖(r : K)‖ < 1 ∧ ‖(i : K)‖ < 1 ∧ (‖(D : K)‖ = 1 ∨ ‖(E : K)‖ = 1) := by
  let _ := residue_char h₃
  obtain ⟨V,hb,hV⟩ := tables θ hθ hθ1 D E r i
  obtain ⟨Y,he,hq⟩ := boundary_rows h₃ h V hV
  have hrow : RowMatch (residue D) (residue E) (residue r ^ 2) (residue i) Y := by
    constructor
    · rw [←hb.six, ←hb.four, ← pow_one Y]; exact he 1 (by decide)
    · rw [←hb.eight, ←hb.four]; exact he 2 (by decide)
    · rw [←hb.ten, ←hb.four]; exact he 3 (by decide)
    · rw [←hb.twelve, ←hb.four]; exact he 4 (by decide)
    · rw [←hb.fourteen, ←hb.four]; exact he 5 (by decide)
  have ne (a : integers K) : residue a ≠ 0 ↔ ‖(a : K)‖ = 1 := by
    rw [ne_eq, valnorm_lt, not_lt]
    exact ⟨le_antisymm a.property, fun e => e.ge⟩
  rw [hb.four] at hq
  rw [← ne D, ← ne E, ← ne r, ← ne i] at hmax
  have hn := hmax.imp_right fun b => b.imp_right fun c => c.imp_left (fun h => pow_ne_zero 2 h)
  obtain ⟨hr,hi,hu⟩ := second_scale hrow hq hn
  rw [←valnorm_lt, ←valnorm_lt, ←ne, ←ne]
  exact ⟨sq_eq_zero_iff.mp hr, hi, hu⟩

omit [IsUltrametricDist K] in
private theorem val_zero : val (1 : K) 0 0 0 0 4 = 0 := by
  have hc : ((stdC (0 : K))^2).trace = 0 := by
    simp [stdC, sq, Matrix.trace, Fin.sum_univ_two]
  have he := moment_four (stdA 1 0 (0 : K)) (stdB 0 0 0) (stdC 0) hc
  rw [moment_eq, std_coords] at he
  apply mul_left_cancel₀ (by norm_num : (6:K) ≠ 0)
  rw [val,he]
  simp [fourth, point]

omit [IsUltrametricDist K] [CharZero K] in
private theorem scale_fits {x r b i s θ : K} {Q : ℚ}
    (h : ∀ n, 4 ≤ n → val 1 x r b i n = (Q : K) * (Pressure.z n : K)*s^n)
    (hθ : θ ≠ 0) :
    Fits (P θ (x/θ^2) (b/θ^2) (r/θ) (i/θ^2)) ((θ⁻¹*s)^2) Q := by
  have he (k : ℕ) : P θ (x/θ^2) (b/θ^2) (r/θ) (i/θ^2) k =
      (Q : K)* (Pressure.z (2*k+4) : K) * (θ⁻¹*s)^(2*k+4) := by
    unfold P
    have hh := val_smul 1 x r b i θ⁻¹ (2*k+4)
    rw [show x / θ^2 * θ = θ⁻¹*x by field_simp,
      show b / θ^2 * θ = θ⁻¹*b by field_simp, div_eq_inv_mul r,
      show i / θ^2 = θ⁻¹^2 * i by rw [div_eq_inv_mul, inv_pow]]
    rw [mul_one] at hh
    rw [hh, h _ (by omega), mul_pow]
    ring
  have hf : P θ (x/θ^2) (b/θ^2) (r/θ) (i/θ^2) 0 = (Q : K) * ((θ⁻¹*s)^2)^2 := by
    rw [he, show 2*0+4 = 4 by decide, show Pressure.z 4 = 1 from
      Pressure.z_table_le_twenty 4 (by decide), Int.cast_one, mul_one, ← pow_mul]
  refine ⟨hf, fun k => ?_⟩
  rw [he, hf, pow_add, pow_mul]
  ring

omit [IsUltrametricDist K] in
private theorem nonzero {x r b i s : K} {Q : ℚ}
    (h : ∀ n, 4 ≤ n → val 1 x r b i n = (Q : K) * (Pressure.z n : K)*s^n)
    (hQ : Q ≠ 0) (hs : s ≠ 0) :
    0 < max ‖x‖ (max ‖b‖ (max ‖r^2‖ ‖i‖)) := by
  by_contra! he
  simp only [max_le_iff, norm_le_zero_iff, sq_eq_zero_iff] at he
  have hv := h 4 le_rfl
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2, val_zero, show Pressure.z 4 = 1 from
    Pressure.z_table_le_twenty 4 (by decide), Int.cast_one, mul_one] at hv
  exact (mul_ne_zero (Rat.cast_ne_zero.mpr hQ) (pow_ne_zero _ hs)) hv.symm

omit [IsUltrametricDist K] [CharZero K] in
private theorem choose_max (x b u i : K) :
    ∃ m : K, ‖m‖ = max ‖x‖ (max ‖b‖ (max ‖u‖ ‖i‖)) ∧
      (‖x‖ = ‖m‖ → x = m) ∧ (‖x‖ < ‖m‖ → ‖b‖ = ‖m‖ → b = m) := by
  rcases le_or_gt (max ‖b‖ (max ‖u‖ ‖i‖)) ‖x‖ with h|h
  · exact ⟨x, (max_eq_left h).symm, fun _ => rfl, fun hn => False.elim (lt_irrefl _ hn)⟩
  rw [max_eq_right h.le]
  rcases le_or_gt (max ‖u‖ ‖i‖) ‖b‖ with h'|h'
  · rw [max_eq_left h'] at h ⊢
    exact ⟨b,rfl, fun hn => False.elim (h.ne hn), fun _ _ => rfl⟩
  rw [max_eq_right h'.le] at h ⊢
  rcases le_total ‖u‖ ‖i‖ with h''|h''
  · rw [max_eq_right h''] at h h' ⊢
    exact ⟨i,rfl, fun hn => False.elim (h.ne hn), fun _ hn => False.elim (h'.ne hn)⟩
  · rw [max_eq_left h''] at h h' ⊢
    exact ⟨u,rfl, fun hn => False.elim (h.ne hn), fun _ hn => False.elim (h'.ne hn)⟩

variable [IsAlgClosed K]

/-- Select one of the two affine charts, giving x priority in a tie. -/
theorem to_chart {x r b i s : K} {Q : ℚ}
    (h₃ : ‖(3 : K)‖ < 1) (tables : BoundaryData K)
    (hQ : Q ≠ 0) (hs : s ≠ 0)
    (h : ∀ n, 4 ≤ n → val 1 x r b i n = (Q : K) * (Pressure.z n : K)*s^n)
    (hx : ‖x‖ < 1) (hr : ‖r‖ < 1) (hb : ‖b‖ < 1) (hi : ‖i‖ < 1) :
    ∃ θ D E r' i' y : K, 0 < ‖θ‖ ∧ ‖θ‖ < 1 ∧ ‖r'‖ < 1 ∧ ‖i'‖ < 1 ∧
      0 < ‖y‖ ∧ Fits (P θ D E r' i') y Q ∧
      ((D = 1 ∧ ‖E‖ ≤ 1) ∨ (E = 1 ∧ ‖D‖ < 1)) := by
  obtain ⟨m,hm,hxm,hbm⟩ := choose_max x b (r^2) i
  have hp : 0 < ‖m‖ := hm.symm ▸ nonzero h hQ hs
  have hu : ‖m‖ < 1 := by
    rw [hm,norm_pow]
    exact max_lt hx (max_lt hb (max_lt (pow_lt_one₀ (norm_nonneg _) hr (by decide)) hi))
  have hm' := hm.ge
  rw [max_le_iff,max_le_iff,max_le_iff] at hm'
  obtain ⟨θ,hθ⟩ := IsAlgClosed.exists_pow_nat_eq m (by decide : 0 < 2)
  have hpn : ‖θ‖ ^ 2 = ‖m‖ := by rw [← norm_pow,hθ]
  have hn : θ ≠ 0 := by
    intro hz
    rw [← hpn,hz,norm_zero,zero_pow (by decide)] at hp
    exact lt_irrefl _ hp
  have ht : ‖θ‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow,hpn]; exact hu)
  have ht' := norm_pos_iff.mpr hn
  have hm0 : m ≠ 0 := norm_pos_iff.mp hp
  have small {a : K} (ha : ‖a‖ ≤ ‖m‖) : a / m ∈ integers K := by
    change ‖a / m‖ ≤ 1
    rw [norm_div,div_le_one hp]
    exact ha
  have units (a : K) : ‖a / m‖ = 1 ↔ ‖a‖ = ‖m‖ := by
    rw [norm_div,div_eq_one_iff_eq hp.ne']
  have rsmall : r/θ ∈ integers K := by
    change ‖r/θ‖ ≤ 1
    rw [norm_div,div_le_one ht']
    exact le_of_sq_le_sq (by rw [hpn,← norm_pow]; exact hm'.2.2.1) (norm_nonneg _)
  have hu₀ : ‖x/m‖ = 1 ∨ ‖b/m‖ = 1 ∨ ‖r/θ‖ = 1 ∨ ‖i/m‖ = 1 := by
    rw [units,units,units]
    have hm1 := hm.le
    rw [le_max_iff,le_max_iff,le_max_iff] at hm1
    rcases hm1 with hu|hu|hu|hu
    · exact .inl (le_antisymm hm'.1 hu)
    · exact .inr (.inl (le_antisymm hm'.2.1 hu))
    · right; right; left
      rw [norm_div,div_eq_one_iff_eq ht'.ne']
      exact le_antisymm (le_of_sq_le_sq (by rw [hpn,← norm_pow]; exact hm'.2.2.1)
        (norm_nonneg _)) (le_of_sq_le_sq (by rw [hpn,← norm_pow]; exact hu) (norm_nonneg _))
    · exact .inr (.inr (.inr (le_antisymm hm'.2.2.2 hu)))
  have hf := scale_fits h hn
  rw [hθ] at hf
  obtain ⟨hr',hi',hu'⟩ := reduce h₃ tables hn ht ⟨_,small hm'.1⟩ ⟨_,small hm'.2.1⟩
    ⟨_,rsmall⟩ ⟨_,small hm'.2.2.2⟩ hf hu₀
  refine ⟨θ, x/m, b/m, r/θ, i/m, _, ht', ht, hr', hi', ?_, hf, ?_⟩
  · exact norm_pos_iff.mpr (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero hn) hs))
  · rcases lt_or_eq_of_le hm'.1 with hx'|hx'
    · have hb' := hu'.resolve_left (fun h => hx'.ne ((units _).mp h))
      exact .inr ⟨(div_eq_one_iff_eq hm0).mpr (hbm hx' ((units _).mp hb')),
        by rw [norm_div,div_lt_one hp]; exact hx'⟩
    · exact .inl ⟨(div_eq_one_iff_eq hm0).mpr (hxm hx'),small hm'.2.1⟩
