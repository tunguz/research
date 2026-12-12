import HopfLength

/- In the homogeneous metric the two regular rods have a common
second component and the angular connection has constant slope. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Hopf
open Global AdSGeometry
variable {a : Space} {m s : ℝ} {x : E}

def P (m : ℝ) := 2*m*(1-m)
def B (m : ℝ) := 1-3*m
def rate (m : ℝ) :=
  Real.sqrt (8*m^3*(1-m)^2*(1-2*m))/(m*P m^2)
def scale (m : ℝ) := m*Real.sqrt (P m)/B m

theorem positive (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q) :
    0 < m ∧ 0 < P m ∧ 0 < B m ∧ 0 < rate m ∧ 0 < scale m := by
  have hz : (0:ℝ) ∈ J := by constructor <;> norm_num
  have hi := Ioo_subset_Icc_self hz
  have pm := (a.model.pg _ hi).trans_eq (ma.2 _ hi).1
  have pp : 0 < P m := (a.model.pp _ hi).trans_eq (ma.2 _ hi).2.1
  have pb : 0 < B m := by simpa [B] using (a.model.pq _ hz).trans_eq (ma.2 _ hi).2.2
  have pk := ha.pos.trans_eq ma.1
  exact ⟨pm,pp,pb,by unfold rate; positivity, by unfold scale; positivity⟩

theorem affine (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q)
    {t : ℝ} (ht : t ∈ I) : a.ω t = a.ω 0 + rate m*t := by
  let f := fun x => a.ω x - rate m*x
  have d (x) (hx : x ∈ J) : HasDerivAt f 0 x := by
    have hi := Ioo_subset_Icc_self hx
    refine ((ha.law x hx).fun_sub ((hasDerivAt_id' x).const_mul (rate m))).congr_deriv ?_
    rw [ma.1,(ma.2 _ hi).1,(ma.2 _ hi).2.1,mul_one]
    exact sub_self _
  have cf : ContinuousOn f I := ha.smooth.continuousOn.sub (by fun_prop)
  have eq : EqOn f (fun _ => a.ω 0) J := by
    intro x hx
    have hz : (0:ℝ) ∈ J := by constructor <;> norm_num
    have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ hy => (d _ hy).differentiableAt.differentiableWithinAt)
      (fun _ hy => (d _ hy).deriv) hx hz
    simpa [f] using e
  exact sub_eq_iff_eq_add.mp (closed_eq cf continuousOn_const eq ht)

theorem rod_scale (ma : Homogeneous a.K m a.G a.P a.Q) (hs : s^2 = 1) :
    Disk.scale a s = scale m := by
  have he := Disk.endpoint hs
  let q := fun t : ℝ => (1-3*m)*(1-t^2)
  have eq : EqOn a.Q q I := fun _ ht => (ma.2 _ ht).2.2
  have ds : Disk.slope s a.Q = 2*B m := by
    have d := (((hasDerivAt_id' (-s)).fun_pow 2).const_sub 1).const_mul (1-3*m)
    rw [Disk.slope,derivWithin_congr eq (eq he)]
    change derivWithin (fun t => (1-3*m)*(1-t^2)) I (-s)*s = _
    rw [d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc a.model.ordered _ he)]
    simp only [Nat.reduceSub,pow_one,B]
    linear_combination (2*(1-3*m))*hs
  rw [Disk.scale,ds,(ma.2 _ he).1,(ma.2 _ he).2.1,scale,P]
  ring

theorem angles (ha : Twisted a) (w : E) :
    θ w = -a.ω (-1)*Disk.scale a 1*left a w - a.ω 1*Disk.scale a (-1)*right a w ∧
    η w = Disk.scale a 1*left a w + Disk.scale a (-1)*right a w := by
  have e := pack_phase ha w
  have h1 := congrArg θ e
  have h2 := congrArg η e
  have lu : left a w = 2*Real.pi * (phase a w).1 := rfl
  have ru : right a w = 2*Real.pi * (phase a w).2 := rfl
  rw [lu,ru]
  rw [pack,shift_theta,show θ (v w,r w,X w,0,0) = 0 from rfl,zero_add] at h1
  rw [pack,shift_eta,show η (v w,r w,X w,0,0) = 0 from rfl,zero_add] at h2
  simp [rods,Lens.basis,Disk.rod,axisVector] at h1 h2
  exact ⟨by linear_combination -h1,by linear_combination -h2⟩

theorem hopf_angles (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q)
    (hx : x ∈ band) (w : E) :
    θ w + a.ω (X x)*η w = 2*scale m*rate m*contact (z a x) (Dz a x w) ∧
    η w = scale m*(left a w + right a w) := by
  obtain ⟨h1,h2⟩ := angles ha w
  have hi := Ioo_subset_Icc_self (show X x ∈ J from hx)
  rw [h1,h2,rod_scale ma (by norm_num : (1:ℝ)^2 = 1),
    rod_scale ma (by norm_num : (-1:ℝ)^2 = 1),affine ha ma hi,
    affine ha ma (left_mem_Icc.mpr a.model.ordered.le),
    affine ha ma (right_mem_Icc.mpr a.model.ordered.le),angular a hx]
  unfold d₁ d₂
  rw [show ξ x = X x from rfl]
  constructor <;> ring

#print axioms affine
#print axioms rod_scale
#print axioms hopf_angles
end PC3461.Hopf
end
