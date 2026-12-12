import NegativeNormalization
import NegativeReduction
import GlobalResult

/- Normalization starting from the original vacuum equations, allowing
either sign of the twist and any nondegenerate orbit interval. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Norm
open Global PositiveReduction PositiveTwist

structure Frame (Λ a b : ℝ) (d : OrbitData) where
  neg : Λ < 0
  reg : RegularSphericalData a b d
  c : ℝ
  k : ℝ
  pc : 0 < c
  nk : k ≠ 0
  law : ∀ x ∈ Ioo a b, twist d x = k
  data : Negative.System Λ c (k^2) a b d.gamma d.g11 (Q d)

variable {Λ a b : ℝ} {d : OrbitData}

theorem exists_frame (hl : Λ < 0) (r : RegularSphericalData a b d) (v : VacuumEquations Λ a b d) :
    Nonempty (Frame Λ a b d) := by
  obtain ⟨c,k,pc,nk,e,sys⟩ := Negative.necessary hl r v
  exact ⟨⟨hl,r,c,k,pc,nk,e,sys⟩⟩

namespace Frame
variable (p : Frame Λ a b d)
def α (a b : ℝ) := 2/(b-a)
def ε := if p.k < 0 then (-1:ℝ) else 1
def δ := p.ε * (-Λ) * Real.sqrt (-Λ) / (α a b * p.c)
def φ (a b x : ℝ) := a+(x+1)/α a b
def ψ (a b x : ℝ) := α a b*(x-a)-1

theorem epsilon_sq : p.ε^2 = 1 := by unfold ε; split <;> norm_num
theorem epsilon_k : p.ε*p.k = |p.k| := by
  unfold ε
  split
  · next h => rw [abs_of_neg h,neg_one_mul]
  next h => rw [abs_of_nonneg (not_lt.mp h),one_mul]

include p in
theorem alpha_pos : 0 < α a b := div_pos (by norm_num) (sub_pos.mpr p.data.ordered)

theorem delta_sq : p.δ^2 = (-Λ)^3/((α a b)^2*p.c^2) := by
  unfold δ
  rw [div_pow,mul_pow,mul_pow,mul_pow,p.epsilon_sq,Real.sq_sqrt (neg_pos.mpr p.neg).le]
  ring

theorem delta_ne : p.δ ≠ 0 := by
  have h := p.epsilon_sq
  have ne : p.ε ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have l := neg_pos.mpr p.neg
  have c := p.pc
  have u := p.alpha_pos
  unfold δ
  exact div_ne_zero (mul_ne_zero (mul_ne_zero ne l.ne') (Real.sqrt_pos.mpr l).ne')
    (mul_ne_zero u.ne' c.ne')

include p in
theorem right (x : ℝ) : φ a b (ψ a b x) = x := by
  have h := p.alpha_pos
  unfold φ ψ
  field_simp
  ring

include p in
theorem left (x : ℝ) : ψ a b (φ a b x) = x := by
  have h := p.alpha_pos
  unfold φ ψ
  field_simp
  ring

theorem dφ (a b x : ℝ) : HasDerivAt (φ a b) (1/α a b) x :=
  (((hasDerivAt_id' x).add_const 1).div_const (α a b)).const_add a

include p in
theorem mono : StrictMono (φ a b) := strictMono_of_deriv_pos fun x => by
  rw [(dφ a b x).deriv]
  exact one_div_pos.mpr p.alpha_pos

@[simp] theorem first (a b : ℝ) : φ a b (-1) = a := by simp [φ]

include p in
theorem last : φ a b 1 = b := by
  have e := sub_pos.mpr p.data.ordered
  unfold φ α
  field_simp
  ring

include p in
theorem closed (x : ℝ) : φ a b x ∈ Icc a b ↔ x ∈ I := by
  exact ⟨fun ⟨l,r⟩ => ⟨p.mono.le_iff_le.mp (by rw [first]; exact l),
    p.mono.le_iff_le.mp (by rw [p.last]; exact r)⟩,fun ⟨l,r⟩ =>
      ⟨(first a b).symm.le.trans (p.mono.monotone l),(p.mono.monotone r).trans p.last.le⟩⟩

include p in
theorem opened (x : ℝ) : φ a b x ∈ Ioo a b ↔ x ∈ J := by
  exact ⟨fun ⟨l,r⟩ => ⟨p.mono.lt_iff_lt.mp (by rw [first]; exact l),
    p.mono.lt_iff_lt.mp (by rw [p.last]; exact r)⟩,fun ⟨l,r⟩ =>
      ⟨(first a b).symm.le.trans_lt (p.mono l),(p.mono r).trans_le p.last.le⟩⟩

def G (x : ℝ) := -Λ*d.gamma (φ a b x)/p.c
def P (x : ℝ) := -Λ*d.g11 (φ a b x)/p.c^2
def Qn (x : ℝ) := (α a b)^2*(Q d (φ a b x)/p.c)
def K := (-Λ)^3*p.k^2/p.c^6
def om (x : ℝ) := p.c/p.δ * (d.g12 (φ a b x)/d.g11 (φ a b x))

theorem model : Model p.K p.G p.P p.Qn :=
  (NegativeNormalization.reparametrize (NegativeNormalization.normalize p.data p.neg p.pc)
    p.alpha_pos (show ContDiff ℝ ∞ (φ a b) by unfold φ; fun_prop) (dφ a b) (first a b) p.last).1

theorem smooth : ContDiffOn ℝ ∞ p.om I := by
  have om := p.reg.smooth_g12.div p.reg.smooth_g11 (fun x hx => (p.data.pp x hx).ne')
  exact contDiffOn_const.mul (om.comp (show ContDiffOn ℝ ∞ (φ a b) I by unfold φ; fun_prop)
    (fun x hx => (p.closed x).mpr hx))

theorem sqrtK : Real.sqrt p.K = (-Λ)*Real.sqrt (-Λ)*|p.k|/p.c^3 := by
  have l := neg_pos.mpr p.neg
  have c := p.pc
  have k := p.nk
  apply (Real.sqrt_eq_iff_eq_sq (by unfold K; positivity) (by positivity)).mpr
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt l.le,sq_abs,K]
  ring

theorem twist_rate (x : ℝ) (hx : x ∈ J) :
    HasDerivAt p.om (Real.sqrt p.K / (p.G x*p.P x^2)) x := by
  have hi := (p.opened x).mpr hx
  have hd := (omega_deriv p.reg hi).comp x (dφ a b x)
  refine (hd.const_mul (p.c/p.δ)).congr_deriv ?_
  have l := neg_pos.mpr p.neg
  have a0 := p.alpha_pos
  have c := p.pc
  have g := p.data.pg _ (Ioo_subset_Icc_self hi)
  have h := p.data.pp _ (Ioo_subset_Icc_self hi)
  have e : p.ε ≠ 0 := by intro ew; have := p.epsilon_sq; rw [ew] at this; norm_num at this
  rw [p.sqrtK,← p.epsilon_k,p.law _ hi,G,P,δ]
  field_simp
  rw [p.epsilon_sq,Real.sq_sqrt l.le]
  field_simp [p.neg.ne]

def space : Space := modelSpace p.model p.om

theorem full : Full p.space := full_model p.model p.smooth

theorem twisted : Twisted p.space := by
  have k := p.nk
  have l := neg_pos.mpr p.neg
  have c := p.pc
  exact ⟨show 0 < p.K by unfold K; positivity,p.smooth,p.twist_rate⟩

#print axioms model
#print axioms twisted
#print axioms full
end Frame
#print axioms exists_frame
end PC3461.Norm
end
