import RVScalarDecay
import RVScalarStep
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A monotone observable calibrated at fields $H_n=1/(n^3 u_n)$ acquires
regular variation from the fixed-dilation ratios of the positive sequence
$u_n$. The sequence of sampling fields need not itself be monotone.
-/

open Filter Real
open scoped Topology

namespace Ising3D

/-- A first crossing picks a sample asymptotic to each small field. -/
private theorem rv_nearest {H : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 < H n) (hz : Tendsto H atTop (𝓝 0))
    (hn : Tendsto (fun n => H (n+1) / H n) atTop (𝓝 1)) :
    ∃ k : ℝ → ℕ, Tendsto k (𝓝[>] 0) atTop ∧
      Tendsto (fun h => h / H (k h)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  have hneg : Tendsto (fun n => -log (H n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp
      (tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hp⟩))
  have cross (h : ℝ) (hh : h ∈ Set.Ioo 0 (H N)) :
      ∃ n, N ≤ n ∧ H (n + 1) < h ∧ h ≤ H n := by
    obtain ⟨n, hn', hhi, hlo⟩ := hneg.exists_le_lt_succ (a := N) (x := -log h)
      (neg_le_neg (log_le_log hh.1 hh.2.le))
    exact ⟨n, hn', (log_lt_log_iff (hN _ (Nat.le_succ_of_le hn')) hh.1).mp
      (neg_lt_neg_iff.mp hlo), (log_le_log_iff hh.1 (hN _ hn')).mp (neg_le_neg_iff.mp hhi)⟩
  let k (h : ℝ) := if hh : h ∈ Set.Ioo 0 (H N) then (cross h hh).choose else N
  have hb : ∀ᶠ h in 𝓝[>] 0, N ≤ k h ∧ H (k h + 1) < h ∧ h ≤ H (k h) := by
    filter_upwards [Ioo_mem_nhdsGT (hN N le_rfl)] with h hh
    simpa only [k, dite_eq_left hh] using (cross h hh).choose_spec
  have hk : Tendsto k (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 ?_
    intro M
    induction M with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ M ih =>
      filter_upwards [ih, hb, Ioo_mem_nhdsGT (hN (max (M+1) N) (le_max_right _ _))]
        with h hm ⟨hkn,hlo,_⟩ hh
      refine Nat.succ_le_of_lt (lt_of_le_of_ne hm ?_)
      intro he
      rw [he, max_eq_left (Nat.le_succ_of_le hkn)] at hh
      exact (not_lt_of_ge hlo.le) hh.2
  refine ⟨k, hk, (hn.comp hk).squeeze' tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [hb] with h b
    exact div_le_div_of_nonneg_right b.2.1.le (hN _ b.1).le
  · filter_upwards [hb] with h b
    exact (div_le_one (hN _ b.1)).mpr b.2.2

/-- Dilating the radius by $a^{1/(d-3)}$ scales the field by $a$.
Both responses in the comparison use the same denominator $u_n$. -/
private theorem rv_dilate {m : ℝ → ℝ} {u H : ℕ → ℝ} {d C : ℝ}
    (hd3 : d < 3) (hp : ∀ᶠ n in atTop, 0 < u n)
    (hu : ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ => u ⌊r * (n : ℝ)⌋₊ / u n)
      atTop (𝓝 (r ^ (-d))))
    (hH : ∀ n : ℕ, H n = ((n : ℝ)^3 * u n)⁻¹)
    (hs : Tendsto (fun n : ℕ => m (H n) / u n) atTop (𝓝 C))
    (a : ℝ) (ha : 0 < a) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n => H (j n) / H n) atTop (𝓝 a) ∧
      Tendsto (fun n => m (H (j n)) / u n) atTop (𝓝 (C * a ^ (d/(3-d)))) := by
  let r := a ^ (d - 3)⁻¹
  have hr : 0 < r := rpow_pos_of_pos ha _
  have hne := (sub_neg.mpr hd3).ne
  have hr1 : r ^ (d-3) = a := by
    rw [show r = a ^ (d-3)⁻¹ from rfl, ← rpow_mul ha.le, inv_mul_cancel₀ hne, rpow_one]
  have hr2 : r ^ (-d) = a ^ (d/(3-d)) := by
    rw [show r = a ^ (d-3)⁻¹ from rfl, ← rpow_mul ha.le,
      show (d-3)⁻¹ * -d = d/(3-d) by rw [← neg_sub d 3, div_neg, div_eq_mul_inv]; ring]
  let j (n : ℕ) := ⌊r * (n : ℝ)⌋₊
  have ht : Tendsto (fun n : ℕ => r * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  have hj : Tendsto j atTop atTop := tendsto_nat_floor_atTop.comp ht
  have hscale : Tendsto (fun n => (j n : ℝ) / (n : ℝ)) atTop (𝓝 r) := by
    have hh := (tendsto_nat_floor_div_atTop.comp ht).mul_const r
    rw [one_mul] at hh
    refine hh.congr fun n => ?_
    change (j n : ℝ) / (r * (n : ℝ)) * r = _
    rw [mul_comm r, ← div_div, div_mul_cancel₀ _ hr.ne']
  have hur : Tendsto (fun n => u (j n) / u n) atTop (𝓝 (r ^ (-d))) := hu r hr
  refine ⟨j, hj, ?_, ?_⟩
  · have hi := ((hscale.pow 3).mul hur).inv₀
      (mul_ne_zero (pow_ne_zero _ hr.ne') (rpow_pos_of_pos hr _).ne')
    have hh : (r ^ 3 * r ^ (-d))⁻¹ = a := by
      rw [rpow_neg hr.le, ← div_eq_mul_inv, inv_div, ← rpow_natCast r 3,
        ← rpow_sub hr]; norm_num; exact hr1
    rw [hh] at hi
    refine hi.congr fun n => ?_
    rw [div_pow, ← mul_div_mul_comm, hH, hH, inv_div_inv, inv_div]
  · have hi := (hs.comp hj).mul hur
    rw [hr2] at hi
    refine hi.congr' ?_
    filter_upwards [hj.eventually hp] with n hn
    exact div_mul_div_cancel₀ hn.ne'

/-- At a fixed multiple of the small field, bracket the response by
samples whose field ratios tend to nearby constants from either side. -/
private theorem rv_response {m : ℝ → ℝ} {u H : ℕ → ℝ}
    {k : ℝ → ℕ} {p C : ℝ} (hp : ∀ᶠ n in atTop, 0 < u n)
    (hH : ∀ᶠ n in atTop, 0 < H n)
    (hm : MonotoneOn m (Set.Ici 0)) (hk : Tendsto k (𝓝[>] 0) atTop)
    (ha : Tendsto (fun h => h / H (k h)) (𝓝[>] 0) (𝓝 1))
    (hs : ∀ a : ℝ, 0 < a → ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n => H (j n) / H n) atTop (𝓝 a) ∧
      Tendsto (fun n => m (H (j n)) / u n) atTop (𝓝 (C * a ^ p)))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun h => m (t*h)/u (k h)) (𝓝[>] 0) (𝓝 (C * t ^ p)) := by
  have htarget : Tendsto (fun h => t*h / H (k h)) (𝓝[>] 0) (𝓝 t) := by
    have h := ha.const_mul t
    rw [mul_one] at h
    exact h.congr fun _ => (mul_div_assoc _ _ _).symm
  have hc : Tendsto (fun a => C * a ^ p) (𝓝 t) (𝓝 (C * t ^ p)) :=
    (continuousAt_rpow_const t p (Or.inl ht.ne')).tendsto.const_mul C
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < t*h :=
    eventually_mem_nhdsWithin.mono fun _ hh => mul_pos ht hh
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a, ⟨hap,hat⟩,hab⟩ := ((show ∀ᶠ a in 𝓝[<] t, a ∈ Set.Ioo 0 t from
      Ioo_mem_nhdsLT ht).and ((hc.mono_left nhdsWithin_le_nhds).eventually_const_lt hb)).exists
    obtain ⟨j,hj,hf,hg⟩ := hs a hap
    filter_upwards [(hg.comp hk).eventually_const_lt hab, (hf.comp hk).eventually_lt htarget hat,
        hk.eventually hp, hk.eventually hH, (hj.comp hk).eventually hH, hpos]
      with h hb' hf' hu hn hj' ht'
    have hle : H (j (k h)) ≤ t*h :=
      ((div_lt_div_iff_of_pos_right hn).mp hf').le
    exact hb'.trans_le (div_le_div_of_nonneg_right (hm hj'.le ht'.le hle) hu.le)
  · intro b hb
    obtain ⟨a, hat,hab⟩ := ((show ∀ᶠ a in 𝓝[>] t, t < a from
      eventually_mem_nhdsWithin).and ((hc.mono_left nhdsWithin_le_nhds).eventually_lt_const hb)).exists
    obtain ⟨j,hj,hf,hg⟩ := hs a (ht.trans hat)
    filter_upwards [(hg.comp hk).eventually_lt_const hab, htarget.eventually_lt (hf.comp hk) hat,
        hk.eventually hp, hk.eventually hH, (hj.comp hk).eventually hH, hpos]
      with h hb' hf' hu hn hj' ht'
    have hle : t*h ≤ H (j (k h)) :=
      ((div_lt_div_iff_of_pos_right hn).mp hf').le
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hm ht'.le hj'.le hle) hu.le) hb'

/-- Calibrating the monotone response at one field per radius is enough
to obtain the ratio law at every positive field multiplier. -/
theorem rv_of_samples {m : ℝ → ℝ} {u : ℕ → ℝ} {d C : ℝ}
    (_hd : 0 < d) (hd3 : d < 3) (hc : 0 < C) (hp : ∀ᶠ n in atTop, 0 < u n)
    (hu : ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ => u ⌊r * (n : ℝ)⌋₊ / u n)
      atTop (𝓝 (r ^ (-d))))
    (hs : Tendsto (fun n : ℕ => m (((n : ℝ)^3 * u n)⁻¹) / u n) atTop (𝓝 C))
    (hm : MonotoneOn m (Set.Ici 0)) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun h => m (t*h) / m h) (𝓝[>] 0) (𝓝 (t ^ (d/(3-d)))) := by
  let H (n : ℕ) := ((n : ℝ)^3 * u n)⁻¹
  have hH : ∀ᶠ n in atTop, 0 < H n := by
    filter_upwards [hp, eventually_gt_atTop 0] with n hn hn'
    exact inv_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr hn') _) hn)
  obtain ⟨k,hk,ha⟩ := rv_nearest hH (rv_sample_zero hd3 hp hu) (rv_sample_step hc hp hs hm)
  have hall := rv_response hp hH hm hk ha (rv_dilate hd3 hp hu (fun _ => rfl) hs)
  have hone := hall 1 one_pos
  simp only [one_mul, one_rpow, mul_one] at hone
  have h := (hall t ht).div hone hc.ne'
  rw [mul_div_cancel_left₀ _ hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [hk.eventually hp] with h hh
  exact div_div_div_cancel_right₀ hh.ne' _ _

end Ising3D

#print axioms Ising3D.rv_of_samples
