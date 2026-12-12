import RicciComponents

/- A coordinate Einstein equation on a dense set extends through a C² nonsingular point. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

variable {a : Chart} {x : E}

theorem Nonsingular.inv_cont (n : Nonsingular a x) (h : Smooth a x) :
    ContinuousAt (fun y => (coeff a y).inverse) x :=
  ((ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n:=2) n).continuousAt).comp
    (ContDiffAt.continuousAt h)

theorem conn_cont (n : Nonsingular a x) (h : Smooth a x) (u w : E) :
    ContinuousAt (fun y => conn a y u w) x := by
  change ContinuousAt (fun y => (coeff a y).inverse (lower (fderiv ℝ (coeff a) y) u w)) x
  apply (n.inv_cont h).clm_apply
  apply cont_of_eval
  intro z
  have c (p i j : E) : ContinuousAt (fun y => fderiv ℝ (coeff a) y p i j) x :=
    ((h.d₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  exact (((c u w z).add (c w u z)).sub (c z u w)).div_const 2

theorem curvature_cont (n : Nonsingular a x) (h : Smooth a x) (l u w : E)
    {q : E → E} (c : ContinuousAt q x) : ContinuousAt (fun y => R a y l u (q y) w) x := by
  have d := (ContDiffAt.fderiv_right h (m:=1) (by norm_num)).continuousAt_fderiv (by norm_num)
  have v : ContinuousAt (fun y => (fderiv ℝ (fderiv ℝ (coeff a)) y)) x := d
  have b {p i j k : E → E} (p₁ : ContinuousAt p x) (i₁ : ContinuousAt i x)
      (j₁ : ContinuousAt j x) (k₁ : ContinuousAt k x) :
      ContinuousAt (fun y => fderiv ℝ (fderiv ℝ (coeff a)) y (p y) (i y) (j y) (k y)) x :=
    (((v.clm_apply p₁).clm_apply i₁).clm_apply j₁).clm_apply k₁
  have cg := ContDiffAt.continuousAt h
  have d' (z : E) : ContinuousAt (fun y => conn a y z (q y)) x := by
    let F : E → E →L[ℝ] E := fun y => LinearMap.toContinuousLinearMap (conn a y z)
    have hc : ContinuousAt F x := cont_of_eval (conn_cont n h z)
    exact hc.clm_apply c
  have fixed (u : E) : ContinuousAt (fun _ : E => u) x := continuousAt_const
  exact (((((b c (fixed u) (fixed l) (fixed w)).add
    (b (fixed w) (fixed l) (fixed u) c)).sub (b (fixed w) (fixed u) (fixed l) c)).sub
    (b c (fixed l) (fixed u) (fixed w))).div_const 2).add
      ((cg.clm_apply (conn_cont n h l w)).clm_apply (d' u)) |>.sub
      ((cg.clm_apply (d' l)).clm_apply (conn_cont n h u w))

theorem extend (h : Smooth a x) (n : Nonsingular a x)
    (fr : ∃ᶠ y in 𝓝 x, Nonsingular a y ∧ Einstein a y) : Einstein a x := by
  apply of_frame n n.dual
  intro u w
  have cr : ContinuousAt (fun y => contraction a y basis (raised a y) u w) x :=
    cont_five (A:=fun i y => R a y (basis i) u (raised a y i) w) fun i => curvature_cont n h _ u w
      ((n.inv_cont h).clm_apply continuousAt_const)
  have cg : ContinuousAt (fun y => -a.g y u w) x := (h.d u w).continuousAt.neg
  exact tendsto_nhds_unique_of_frequently_eq cr.tendsto cg.tendsto
    (fr.mono fun _ hy => hy.2.2 _ _ hy.1.dual u w)

#print axioms curvature_cont
#print axioms extend
end PC3461.Ricci
end
