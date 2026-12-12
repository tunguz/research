import OrderResult

/- Analytic divided difference along a fixed direction with all the
other variables free. The proof telescopes each multilinear coefficient,
which need not be symmetric. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


namespace Difference
open scoped NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

private def pick (i : Fin (n+1)) (j : Fin n) : E × E →L[ℝ] E :=
  if i.succAbove j < i then ContinuousLinearMap.fst ℝ E E else ContinuousLinearMap.snd ℝ E E

private def coef (p : FormalMultilinearSeries ℝ E ℝ) (e : E) :
    FormalMultilinearSeries ℝ (E × E) ℝ := fun n =>
  ∑ i : Fin (n+1), ((p (n+1)).curryMid i e).compContinuousLinearMap (pick i)

private theorem bound (p : FormalMultilinearSeries ℝ E ℝ) (e : E) (n : ℕ) :
    ‖coef p e n‖ ≤ 2^n * (‖p (n+1)‖*‖e‖) := by
  have h : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n))
  unfold coef
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (‖p (n+1)‖*‖e‖) ?_).trans
  · simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right h
      (show 0≤‖p (n+1)‖*‖e‖ by positivity)
  intro i _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
  · have b := ((p (n+1)).curryMid i).le_opNorm e
    rw [ContinuousMultilinearMap.norm_curryMid] at b
    exact b
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  unfold pick
  split
  · exact ContinuousLinearMap.norm_fst_le ..
  exact ContinuousLinearMap.norm_snd_le ..

private theorem positive {p : FormalMultilinearSeries ℝ E ℝ}
    (h : 0<p.radius) (e : E) : 0<(coef p e).radius := by
  obtain ⟨r,pr,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have rr := ENNReal.coe_pos.mp pr
  have re : 0<(r:ℝ) := by exact_mod_cast rr
  obtain ⟨C,_,l⟩ := p.norm_mul_pow_le_of_lt_radius hr
  have v : (0:ℝ≥0∞)<↑(r/2:ℝ≥0) := ENNReal.coe_pos.mpr (by positivity)
  apply v.trans_le
  refine (coef p e).le_radius_of_bound (C*‖e‖/r) ?_
  intro n
  rw [NNReal.coe_div,NNReal.coe_ofNat]
  calc
    _ ≤ 2^n * (‖p (n+1)‖*‖e‖)*((r:ℝ)/2)^n :=
        mul_le_mul_of_nonneg_right (bound p e n) (by positivity)
    _ = ‖p (n+1)‖*(r:ℝ)^(n+1)*‖e‖/r := by rw [div_pow,pow_succ]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (l _) (norm_nonneg _)) re.le

private def row (x y : E) (k : ℕ) (j : Fin (n+1)) := if j.val < k then x else y

private theorem identify (p : FormalMultilinearSeries ℝ E ℝ)
    (x y e : E) {d : ℝ} (v : x-y=d • e) (n : ℕ) :
    d * coef p e n (fun _ => (x,y)) = p (n+1) (fun _ => x) - p (n+1) (fun _ => y) := by
  let f := fun k => p (n+1) (row x y k)
  have a : f (n+1)=p (n+1) (fun _ => x) := by
    unfold f
    congr 1
    funext j
    exact ite_eq_left j.isLt
  have b : f 0=p (n+1) (fun _ => y) := by
    unfold f
    congr 1
  rw [← a,← b,← Finset.sum_range_sub f,← Fin.sum_univ_eq_sum_range]
  simp only [coef,sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let m := fun j => pick i j (x,y)
  have l : i.insertNth x m = row x y (i.val+1) := by
    refine Fin.insertNth_eq_iff.mpr ⟨by simp [row],?_⟩
    funext j
    have q := i.succAbove_ne j
    have z : (i.succAbove j).val < i.val+1 ↔ i.succAbove j < i := by omega
    simp [Fin.removeNth,m,pick,row,z]
    split <;> rfl
  have r : i.insertNth y m = row x y i.val := by
    refine Fin.insertNth_eq_iff.mpr ⟨by simp [row],?_⟩
    funext j
    simp only [Fin.removeNth,m,pick,row,Fin.lt_def]
    split <;> rfl
  change d*((p (n+1)).curryMid i e m) = f (i.val+1)-f i.val
  unfold f
  rw [← l,← r,← ContinuousMultilinearMap.curryMid_apply,← ContinuousMultilinearMap.curryMid_apply,
    ← sub_apply,← map_sub,v,map_smul,
    smul_apply,smul_eq_mul]

theorem factor {f : E → ℝ} {x : E} (a : AnalyticAt ℝ f x) (e : E) :
    ∃ D : E × E → ℝ, AnalyticAt ℝ D 0 ∧ ∀ᶠ z in 𝓝 (0:E × E),
      ∀ d : ℝ, z.1-z.2=d • e → f (x+z.1)-f (x+z.2)=d*D z := by
  obtain ⟨p,h⟩ := a
  have l := (coef p e).hasFPowerSeriesOnBall (positive h.radius_pos e)
  refine ⟨(coef p e).sum,⟨_,_,l⟩,?_⟩
  filter_upwards [(continuous_fst.tendsto (0:E × E)).eventually h.eventually_hasSum,
    (continuous_snd.tendsto (0:E × E)).eventually h.eventually_hasSum,
    l.eventually_hasSum] with z u v w d e₀
  rw [zero_add] at w
  have i := (hasSum_nat_add_iff' 1).mpr (u.sub v)
  have t : p 0 (fun _ => z.1)=p 0 (fun _ => z.2) := by congr 1; ext k; exact k.elim0
  simp only [Finset.sum_range_one,t,sub_self,sub_zero] at i
  refine i.unique ?_
  exact (w.mul_left d).congr_fun (fun n => (identify p z.1 z.2 e e₀ n).symm)

#print axioms factor
end Difference
end PC3461.Nodal
end
