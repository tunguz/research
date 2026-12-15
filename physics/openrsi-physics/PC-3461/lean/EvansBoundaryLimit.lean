import EvansCoordinate
import EvansTransverseDecay

/-! Vanishing boundary variation in the original outer chart. The
parameter family of chart points is arbitrary with fixed latitude and
radius tending to infinity. No condition on the direction of approach
in coordinate time is needed since time is held fixed. -/
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.Evans.Symbol

variable {α : Type*} {F : Filter α} {p : α → Domain} {μ : ℝ}

private theorem radius_limit (hr : Tendsto (fun x => (p x).r) F atTop) :
    Tendsto (fun x => (p x).r / ((p x).r+7/5)) F (𝓝 1) := by
  have h := (((tendsto_inv_atTop_zero.comp hr).const_mul (7/5)).const_add 1).inv₀
    (by norm_num)
  norm_num at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  have hp := (p x).hr
  field_simp

private theorem frame_cont (μ : ℝ) (i j : Fin 4) :
    Continuous (fun t => Geometry.coframe t μ i j) := by
  have h : Continuous (fun t => Geometry.cross t / fibre t) :=
    (show Continuous Geometry.cross by unfold Geometry.cross; fun_prop).div
      (by unfold fibre; fun_prop) (fun t => by unfold fibre; positivity)
  fin_cases i <;> fin_cases j <;> norm_num [Geometry.coframe] <;> first | exact h | fun_prop

private theorem amplitude_cont (μ : ℝ) (i j : Fin 4) :
    Continuous (fun q => Geometry.amplitudes μ q i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [Geometry.amplitudes] <;> fun_prop

private theorem scaled_limit (i j : Fin 4) (μ : ℝ) {u : α → ℝ}
    {q : α → Fin 10 → ℝ} (hu : Tendsto u F (𝓝 1)) (hq : Tendsto q F (𝓝 0)) :
    Tendsto (fun x =>
      let L := Geometry.coframe (u x) μ
      (Lᵀ * Geometry.amplitudes μ (q x) * L) i j) F (𝓝 0) := by
  have hL (k l : Fin 4) := ((frame_cont μ k l).tendsto 1).comp hu
  have hQ (k l : Fin 4) : Tendsto (fun x => Geometry.amplitudes μ (q x) k l) F (𝓝 0) := by
    have he : Geometry.amplitudes μ 0 k l = 0 := by
      fin_cases k <;> fin_cases l <;> norm_num [Geometry.amplitudes]
    rw [← he]
    exact ((amplitude_cont μ k l).tendsto 0).comp hq
  have h := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_finsetSum Finset.univ fun l _ => (hL l i).mul (hQ l k)).mul (hL k j)
  simpa only [mul_zero,Finset.sum_const_zero,zero_mul,Function.comp_apply,
    Matrix.mul_apply,transpose_apply] using h

theorem outer_field_limit (hr : Tendsto (fun x => (p x).r) F atTop)
    (hm : ∀ x, (p x).m = μ) (s : Rate) (a : Amplitude) (τ : ℝ) (i j : Idx) :
    Tendsto (fun x => (response .outer s a τ (p x)).field i j / ((p x).r+7/5))
      F (𝓝 0) := by
  change Tendsto (fun x => W .outer s a τ (p x) (fun t => (top i j t).v) /
    ((p x).r+7/5)) F (𝓝 0)
  induction j using Fin.lastCases with
  | last =>
    change Tendsto (fun x => W .outer s a τ (p x) (fun t => (top i 4 t).v) /
      ((p x).r+7/5)) F (𝓝 0)
    simp only [W_radial,zero_div]
    exact tendsto_const_nhds
  | cast j =>
    induction i using Fin.lastCases with
    | last =>
      have he : top (Fin.last 4) j.castSucc = top j.castSucc 4 := by
        have ho : orient 4 j.castSucc = orient j.castSucc 4 := funext (orient_symm _ _)
        change top 4 _ = _
        rw [top,top,ho]
      simp only [he,W_radial,zero_div]
      exact tendsto_const_nhds
    | cast i =>
      have hq : Tendsto (fun x => Q .outer s a (p x)) F (𝓝 0) := by
        refine tendsto_pi_nhds.mpr fun l => ?_
        have ht := physicalSum_decay .outer s a (Fin.castAdd 10 l) 0
        simp only [pow_zero,one_mul,radialEnd] at ht
        exact ht.comp hr
      have h := (scaled_limit i j μ (radius_limit hr) hq).const_mul (Real.exp (w s * τ))
      rw [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [W_tangent .outer s a τ (p x) i j]
      have hp := (p x).hr
      simp only [hm]
      field_simp

theorem boundary_background (hr : Tendsto (fun x => (p x).r) F atTop)
    (hm : ∀ x, (p x).m = μ) (i j : Fin 4) :
    Tendsto (fun x => background (p x) i.castSucc j.castSucc / ((p x).r+7/5))
      F (𝓝 (Geometry.metric 1 μ i j)) := by
  have hb (t : ℝ) : 0 < fibre t := by unfold fibre; positivity
  have hC : Continuous (fun t => Geometry.metric t μ i j) := by
    have ha : Continuous lapseRatio := by unfold lapseRatio; fun_prop
    have hd : Continuous Geometry.cross := by unfold Geometry.cross; fun_prop
    have hf : Continuous fibre := by unfold fibre; fun_prop
    have ht : Continuous timeCoeff := ha.div (continuous_const.mul hf) fun t =>
      mul_ne_zero (by norm_num) (hb t).ne'
    fin_cases i <;> fin_cases j <;> norm_num [Geometry.metric] <;>
      fun_prop (disch := exact fun x => (hb x).ne')
  refine ((hC.tendsto 1).comp (radius_limit hr)).congr' (Eventually.of_forall fun x => ?_)
  have hp := (p x).hr
  dsimp only [Function.comp_apply,background,of_apply]
  rw [met_tangent,hm,mul_div_cancel_left₀ _ (by positivity)]

/-- Replace the corotating angle ψ by ψ+τ, keeping the time normalization. -/
def nonrotatingFrame : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; -1,1,0,0; 0,0,1,0; 0,0,0,1]

theorem boundary_frame (μ : ℝ) :
    nonrotatingFrameᵀ * Geometry.metric 1 μ * nonrotatingFrame =
      !![-14/19,0,0,0; 0,1,0,μ/2; 0,0,1/(4*(1-μ^2)),0; 0,μ/2,0,1/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nonrotatingFrame,Matrix.mul_apply,Fin.sum_univ_succ,Geometry.metric,
      Geometry.cross,timeCoeff,fibre,lapseRatio]
  ring

#print axioms boundary_background
#print axioms boundary_frame
#print axioms outer_field_limit
end PC3461.Evans.Symbol
