import EvansOrdinary
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The exact singular solutions, in the coordinates of the a posteriori
estimate. The values at the interface are the continuously varying data
obtained from the singular integral equations. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace PC3461.Evans.Pack
open Volterra

def flat : Horizon.Jet →L[ℝ] Vec := flatten.toContinuousLinearMap

def hand (b : Side) (s : Rate) (j : Fin 5) : Vec := flat (((column b j).trial s).endValue)

theorem hand_cont (b : Side) (j : Fin 5) : Continuous (fun s => hand b s j) :=
  flat.continuous.comp (column_cont b j)

def AtZero (b : Side) (v : Vec) (y : ℝ → Vec) : Prop :=
  b = .inner → y 0 = v ∧ ContDiffOn ℝ ∞ y (Ico 0 (cut b))

structure Short (b : Side) (s : Rate) (j : Fin 5) where
  y : ℝ → Vec
  initial_regular : AtZero b (initial b s j) y
  endpoint : y (cut b) = hand b s j
  start : ∀ i, ∃ K : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), |y x i - initial b s j i| ≤ K*x
  cont : ContinuousOn y (Ioc 0 (cut b))
  deriv : ∀ x ∈ Ioo 0 (cut b), HasDerivAt y (motion b x s (y x)) x

theorem short_raw (b : Side) (s : Rate) (j : Fin 5) :
    let p := column b j
    ∃ Y : ℝ → Horizon.Jet,
      (b = .inner → Y 0 = initialJet b s j ∧ ContDiffOn ℝ ∞ Y (Ico 0 1)) ∧
      p.T s 0 = initialJet b s j ∧ Y 1 = (p.trial s).endValue ∧
      ContinuousOn Y J ∧
      (∀ t : J, ‖Y t.val - p.T s t.val‖ ≤ t.val^(index b+1) * (p.trial s).width) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/speed b t) • Horizon.rhs (generator b s)
          (fun x => Arb.f b s x.val) (Arb.C b s) t (Y t.val)) t.val) := by
  cases b with
  | inner =>
    obtain ⟨Y,h0,h1,hr,hc,hb,hd⟩ := horizon_solution j s
    exact ⟨Y,fun _ => ⟨h0,hr⟩,
      (Horizon.inner_degree (Horizon.place (basisColumn j))).choose_spec.2.1 s,
      h1, continuousOn_iff_continuous_domRestrict.mpr hc,hb,hd⟩
  | outer =>
    obtain ⟨Y,h1,_,hc,hb,hd⟩ := infinity_solution j s
    exact ⟨Y,by simp,(Arb.outer_degree (basisColumn j)).choose_spec.2.1 s,h1,
      continuousOn_iff_continuous_domRestrict.mpr hc,hb,hd⟩

theorem short_exists (b : Side) (s : Rate) (j : Fin 5) : Nonempty (Short b s j) := by
  obtain ⟨Y,hr,h0,h1,hc,hb,hd⟩ := short_raw b s j
  let m := (freqDen b:ℝ)
  let f := fun x => m*x
  have hm : 0 < m := freq_pos b
  have he : f (cut b) = 1 := cut_eq b
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_id
  have hder (x) : HasDerivAt f m x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul m
  have hm' : StrictMono f := fun _ _ hx => mul_lt_mul_of_pos_left hx hm
  have hz : f 0 = 0 := mul_zero _
  have hmap : MapsTo f (Ioc 0 (cut b)) J := fun _ hx =>
    ⟨hz ▸ hm' hx.1,le_trans (hm'.monotone hx.2) he.le⟩
  refine ⟨⟨flat ∘ Y ∘ f,?_,?_,?_,flat.continuous.comp_continuousOn
    (hc.comp hf.continuous.continuousOn hmap),?_⟩⟩
  · intro h
    obtain ⟨ha,hs⟩ := hr h
    refine ⟨by rw [Function.comp_apply,Function.comp_apply,hz,ha]; rfl,
      flat.contDiff.comp_contDiffOn (hs.comp hf.contDiffOn ?_)⟩
    exact fun _ hx => ⟨hz ▸ hm'.monotone hx.1,(hm' hx.2).trans_le he.le⟩
  · rw [Function.comp_apply, Function.comp_apply, he, h1]; rfl
  · intro i
    let T := (column b j).T s
    let W := ((column b j).trial s).width
    have ht : Differentiable ℝ (fun x => flat (T (f x)) i) :=
      (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).differentiable.comp
        (flat.differentiable.comp (((column b j).hT s).comp
          (hf.differentiable (by simp))))
    obtain ⟨K,hK⟩ := linear_start (ht 0).hasDerivAt
    refine ⟨m*|W|+K, ?_⟩
    filter_upwards [hK,Ioc_mem_nhdsGT (cut_pos b)] with x hx hxt
    rw [hz, show T 0 = initialJet b s j from h0] at hx
    let t : J := ⟨f x,hmap hxt⟩
    apply (abs_sub_le _ (flat (T t.val) i) _).trans
    rw [add_mul]
    refine add_le_add ?_ hx
    have hn : |flat (Y t.val) i - flat (T t.val) i| ≤ ‖Y t.val - T t.val‖ := by
      rw [← flatten_norm, map_sub, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (flatten (Y t.val) - flatten (T t.val)) i
    apply (hn.trans (hb t)).trans
    have hp := pow_le_of_le_one t.property.1.le t.property.2
      (show index b+1 ≠ 0 by omega)
    rw [mul_right_comm m, show m * x = t.val from rfl]
    exact (mul_le_mul_of_nonneg_left (le_abs_self W) (pow_nonneg t.property.1.le _)).trans
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  · intro x hx
    let t : J := ⟨f x,hmap (Ioo_subset_Ioc_self hx)⟩
    have ht : t.val < 1 := (hm' hx.2).trans_le he.le
    have h := flat.hasFDerivAt.comp_hasDerivAt x ((hd t ht).scomp x (hder x))
    refine h.congr_deriv ?_
    rw [(motion_iff b s ⟨hx.1,(hx.2.trans (cut_lt b)).le⟩ _ _)]
    intro i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact collar_eq b s t x rfl (Y t.val) i

#print axioms short_exists
end PC3461.Evans.Pack
