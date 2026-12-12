import BifurcationInterpolation

/- Move the physical profile to the fixed original interval [-1,1].
The normalization agrees with every global model representing the
same three shooting data. Every derivative, including the one-sided
jets at the axes, varies continuously in the uniform norm. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal
open scoped ContDiff

def slope₀ (u : Root) := 2/extent u
def here (u : Root) (x : ℝ) := (x+1)/slope₀ u
def fixedG (u : Root) := Nodal.warp u ∘ here u
def fixedP (u : Root) := (prof u).p ∘ here u
def fixedQ (u : Root) (x : ℝ) := slope₀ u^2*Nodal.area u (here u x)

variable (u : Root) {x : ℝ}

theorem slope₀_pos : 0<slope₀ u := div_pos (by norm_num) (pos u)
theorem here_d (x : ℝ) : HasDerivAt (here u) (1/slope₀ u) x :=
  ((hasDerivAt_id' x).add_const 1).div_const _

theorem here_left : here u (-1)=0 := by simp [here]
theorem here_right : here u 1=extent u := by
  unfold here slope₀
  field_simp [(pos u).ne']
  ring

theorem here_mono : StrictMono (here u) :=
  strictMono_of_deriv_pos fun x => (here_d u x).deriv.symm ▸ one_div_pos.mpr (slope₀_pos u)

theorem here_maps : MapsTo (here u) Global.I (segment u) :=
  fun _ i => ⟨(here_left u).symm.le.trans ((here_mono u).monotone i.1),
    ((here_mono u).monotone i.2).trans (here_right u).le⟩

theorem fixed : Global.Model u.val.2.2 (fixedG u) (fixedP u) (fixedQ u) ∧
    derivWithin (fixedQ u) Global.I (-1)=slope₀ u := by
  obtain ⟨h,q⟩ := NegativeNormalization.reparametrize (prof u).sys
    (φ:=here u) (slope₀_pos u) (by unfold here; fun_prop) (here_d u) (here_left u) (here_right u)
  exact ⟨h,q.trans (by rw [(prof u).slope,mul_one])⟩

theorem represents_model {G P Q : ℝ → ℝ} (m : Global.Model u.val.2.2 G P Q)
    (l : G (-1)=u.val.1) (p : P (-1)=u.val.2.1) :
    EqOn (fixedG u) G Global.I ∧ EqOn (fixedP u) P Global.I ∧ EqOn (fixedQ u) Q Global.I := by
  apply Catalog.end_unique (fixed u).1 m
  · rw [fixedG,Function.comp_apply,here_left,l]; exact (prof u).first
  rw [fixedP,Function.comp_apply,here_left,p]; exact (prof u).second

theorem fixed_jet (k : ℕ) (i : x ∈ Global.I) :
    iteratedDerivWithin k (fixedG u) Global.I x =
      (1/slope₀ u)^k * jet k u (here u x) := by
  induction k generalizing x with
  | zero => simp [jet,fixedG]
  | succ k ih =>
    have j := ((jet_smooth u k).differentiableOn (by simp) _ (here_maps u i)).hasDerivWithinAt
    have d := (j.comp x (here_d u x).hasDerivWithinAt (here_maps u)).const_mul ((1/slope₀ u)^k)
    have e : EqOn (iteratedDerivWithin k (fixedG u) Global.I)
        (fun y => (1/slope₀ u)^k * (jet k u ∘ here u) y) Global.I := fun _ w => ih w
    rw [iteratedDerivWithin_succ,derivWithin_congr e (e i),
      d.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) _ i)]
    unfold jet
    rw [iteratedDerivWithin_succ]
    ring

def profile : C(Global.I,ℝ) :=
  ⟨fun x => fixedG u x.val,(fixed u).1.cg.continuousOn.domRestrict⟩

def derivative (k : ℕ) : C(Global.I,ℝ) :=
  ⟨fun x => iteratedDerivWithin k (fixedG u) Global.I x.val,by
    have d := ((fixed u).1.cg.continuousOn_iteratedDerivWithin (m:=k)
      (by simp) (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1)))
    exact d.domRestrict⟩

theorem slope₀_cont : Continuous slope₀ :=
  continuous_const.div continuous_extent fun _ => (pos _).ne'

theorem joint_jet (k : ℕ) :
    Continuous (fun z : Root × Global.I => jet k z.1 (here z.1 z.2.val)) := by
  let L := fun z : Root × Global.I => (here z.1 z.2.val,z.1)
  have l : Continuous L := by
    have s := slope₀_cont
    unfold L here
    fun_prop (disch := intro y; exact (slope₀_pos _).ne')
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨H,a,e⟩ := jet_family _ (here_maps z.1 z.2.property) k
  apply (a.continuousAt.comp (f:=ambient ∘ L) (x:=z)
    (ambient_cont.comp l).continuousAt).congr_of_eventuallyEq
  filter_upwards [(l.tendsto z).eventually e] with y v
  exact v (here_maps y.1 y.2.property)

theorem derivative_cont (k : ℕ) : Continuous (fun u => derivative u k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have c := ((continuous_const.div (slope₀_cont.comp (continuous_fst (X:=Root) (Y:=Global.I)))
    (fun _ => (slope₀_pos _).ne') (g:=slope₀ ∘ Prod.fst) (f:=fun _ => (1:ℝ))).pow k).mul
      (joint_jet k)
  exact c.congr fun z => (fixed_jet _ k z.2.property).symm

theorem profile_cont : Continuous profile := by
  have e : profile=(fun u => derivative u 0) := by
    ext u x
    change fixedG u x.val=iteratedDerivWithin 0 (fixedG u) Global.I x.val; rw [iteratedDerivWithin_zero]
  rw [e]
  exact derivative_cont _

#print axioms represents_model
#print axioms profile_cont
#print axioms derivative_cont
end PC3461.Bifurcation
end
