import EvansReflectSystem

/-! Apply the regular singular smoothing theorem to the very columns
used in the Evans determinant. We only replace their endpoint value by
the known one-sided limit, keeping the original solution for z>0. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace PC3461.Evans.Reflect
open Pack

def unpack : Vec →L[ℝ] Horizon.Jet := LinearMap.toContinuousLinearMap {
  toFun := unflatten
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

def indicial : Vec →L[ℝ] Vec :=
  flat.comp (Infinity.M₀.toContinuousLinearMap.comp unpack)

theorem indicial_eq (v : Vec) : indicial (indicial v) = (-2:ℝ) • indicial v := by
  change flatten (Infinity.M₀ (unflatten (flatten (Infinity.M₀ (unflatten v))))) =
    (-2:ℝ) • flatten (Infinity.M₀ (unflatten v))
  rw [flatter,Infinity.indicial,map_smul]

def regular (s : Rate) (Y : ℝ → Vec) (x : ℝ) : Vec :=
  let t := (freqDen .outer:ℝ)*x
  ((freqDen .outer:ℝ)/Arb.f .outer s t) •
    flat ((Horizon.poly (Arb.C .outer s) t) (unpack (Y x)))

theorem regular_smooth (s : Rate) (Y : ℝ → Vec) (n : ℕ)
    (hy : ContDiffOn ℝ n Y (Ico 0 1)) :
    ContDiffOn ℝ n (regular s Y) (Ico 0 1) := by
  let T := fun x => (freqDen .outer:ℝ)*x
  have ht : ContDiff ℝ n T := contDiff_const.mul contDiff_id
  have hf : ContDiff ℝ n (Arb.f .outer s ∘ T) :=
    ((Horizon.finite_poly _).smooth.of_le (by simp)).comp ht
  have hc : ContDiff ℝ n (Horizon.poly (Arb.C .outer s) ∘ T) :=
    ((Horizon.finite_poly _).smooth.of_le (by simp)).comp ht
  have hn (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : (Arb.f .outer s ∘ T) x ≠ 0 :=
    (zero_lt_one.trans_le (Arb.f_bound .outer s (mul_nonneg (freq_pos _).le hx.1))).ne'
  exact (contDiffOn_const.div hf.contDiffOn hn).smul (flat.contDiff.comp_contDiffOn
    (hc.contDiffOn.clm_apply (unpack.contDiff.comp_contDiffOn hy)))

theorem motion_split (s : Rate) (Y : ℝ → Vec) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    motion .outer x s (Y x) = x⁻¹ • indicial (Y x) + regular s Y x := by
  have hp := hx.1
  have hd : value (system .outer s).g x = x^2 * Arb.f .outer s (freqDen .outer*x) :=
    denominator_eq _ _ _
  have hf : 0 < Arb.f .outer s (freqDen .outer*x) :=
    zero_lt_one.trans_le (Arb.f_bound .outer s (mul_nonneg (freq_pos _).le hp.le))
  have he (i : Fin 20) := act_eq .outer s x (unflatten (Y x)) i
  funext i
  rw [unflatter] at he
  rw [motion_val,hd,he]
  simp only [extra,id_eq,generator,LinearMap.neg_apply,map_neg,Pi.neg_apply,neg_neg,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,regular]
  change _ = x⁻¹ * flatten (Infinity.M₀ (unflatten (Y x))) i +
    (freqDen .outer:ℝ)/Arb.f .outer s (freqDen .outer*x) *
    flatten (Horizon.poly (Arb.C .outer s) (freqDen .outer*x) (unflatten (Y x))) i
  generalize Arb.f .outer s (freqDen .outer*x) = z at hf ⊢
  field_simp

def column (s : Rate) (j : Fin 5) (x : ℝ) : Vec :=
  if x = 0 then initial .outer s j else ((family .outer).col s j).y x

theorem column_pos (s : Rate) (j : Fin 5) {x : ℝ} (hx : 0 < x) :
    column s j x = ((family .outer).col s j).y x := ite_eq_right hx.ne'

theorem column_smooth (s : Rate) (j : Fin 5) :
    ContDiffOn ℝ ∞ (column s j) (Ico 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (column s j) (motion .outer x s (column s j x)) x := by
    rw [column_pos s j hx.1]
    refine (((family .outer).equation s j x (Ioo_subset_Ioc_self hx)).hasDerivAt
      (Ioc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq ?_
    exact (eventually_mem_set.mpr (Ioi_mem_nhds hx.1)).mono fun _ hy => column_pos s j hy
  apply smooth_system indicial indicial_eq _ _ _ (regular_smooth s (column s j))
  · intro x hx
    rw [← motion_split s (column s j) hx]
    exact hd x hx
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · subst x
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Ico_subset_Ici_self
    refine tendsto_pi_nhds.mpr fun i => ?_
    have he : Tendsto (fun x => ((family .outer).col s j).y x i) (𝓝[>] 0)
        (𝓝 (initial .outer s j i)) := by
      obtain ⟨K,hK⟩ := ((family .outer).col s j).start i
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hK)
        (by simpa using hz.const_mul K)
    rw [show column s j 0 = initial .outer s j from ite_eq_left rfl]
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [column_pos s j ht]
  exact (hd x ⟨h,hx.2⟩).continuousAt.continuousWithinAt

#print axioms motion_split
#print axioms column_smooth
end PC3461.Evans.Reflect
