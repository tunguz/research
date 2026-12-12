import GlobalCompletion

/- The two label operations realized on the whole lens quotient. In
the reversed case the sphere map exchanges the complex coordinates
and simultaneously conjugates them. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open LensTorus
variable {n : ℕ} [NeZero n] {q w : (ZMod n)ˣ} {sw : Bool}

def exchange (sw : Bool) (z : S3) : S3 :=
  if sw then ⟨reflect z,reflect_mem z.property⟩ else z

def flipPlane (sw : Bool) (p : ℝ × ℝ) :=
  if sw then LensLattice.flip p else p

theorem exchange_cont (sw : Bool) : Continuous (exchange sw) := by
  cases sw
  · exact continuous_id
  apply Continuous.subtype_mk
  change Continuous (fun z : S3 => reflect z.val)
  unfold reflect
  fun_prop

theorem exchange_inv (sw : Bool) (z : S3) : exchange sw (exchange sw z) = z := by
  cases sw
  · rfl
  exact Subtype.ext (reflect_involutive _)

theorem exchange_point {u x : ℝ} (sg : u^2 = 1) (hx : x ∈ I) (p : ℝ × ℝ) :
    exchange (swap u) (point x p) = point (u*x) (flipPlane (swap u) p) := by
  rcases sq_eq_one_iff.mp sg with e|e <;> subst u
  · norm_num [swap,exchange,flipPlane]
  have nh : -x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  rw [neg_one_mul,show swap (-1) = true by simp [swap]]
  apply Subtype.ext
  change reflect (rotate (LensLattice.reduce p) (initial x)) =
    rotate (flip (LensLattice.reduce p)) (initial (-x))
  rw [reflect_rotate,initial_val hx,initial_val nh]
  simp [reflect,radii,sub_eq_add_neg]

theorem exchange_respects (label : w = if sw then q⁻¹ else q)
    {z t : S3} (e : orbit q z = orbit q t) :
    orbit w (exchange sw z) = orbit w (exchange sw t) := by
  cases sw
  · subst w; exact e
  change w = q⁻¹ at label
  subst w
  obtain ⟨θ,hθ,rfl⟩ := (orbit_eq q z t).mp e
  rw [orbit_eq,← flip_map]
  exact ⟨flip θ,⟨θ,hθ,rfl⟩,Subtype.ext (reflect_rotate θ z).symm⟩

def exchangeOrbit (label : w = if sw then q⁻¹ else q) : Horizon q → Horizon w :=
  Quotient.lift (fun z => orbit w (exchange sw z))
    (fun _ _ h => exchange_respects label (Quotient.sound h))

theorem exchangeOrbit_cont (label : w = if sw then q⁻¹ else q) :
    Continuous (exchangeOrbit label) :=
  continuous_quot_lift _ ((orbit_cont w).comp (exchange_cont sw))

theorem exchangeOrbit_left (label : w = if sw then q⁻¹ else q)
    (back : q = if sw then w⁻¹ else w) (z : Horizon q) :
    exchangeOrbit back (exchangeOrbit label z) = z := by
  obtain ⟨t,rfl⟩ := orbit_surj _ z
  exact congrArg (orbit q) (exchange_inv sw t)

omit [NeZero n] in
theorem backLabel (label : w = if sw then q⁻¹ else q) :
    q = if sw then w⁻¹ else w := by cases sw <;> simp_all

def exchangeHomeo (label : w = if sw then q⁻¹ else q) : Horizon q ≃ₜ Horizon w where
  toFun := exchangeOrbit label
  invFun := exchangeOrbit (backLabel label)
  left_inv := exchangeOrbit_left label (backLabel label)
  right_inv := exchangeOrbit_left (backLabel label) label
  continuous_toFun := exchangeOrbit_cont label
  continuous_invFun := exchangeOrbit_cont (backLabel label)

def exchangeSpace (label : w = if sw then q⁻¹ else q) : Spacetime q ≃ₜ Spacetime w :=
  (Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr (exchangeHomeo label))

theorem exchangeSpace_apply (label : w = if sw then q⁻¹ else q) (V R : ℝ) (z : S3) :
    exchangeSpace label (V,R,orbit q z) = (V,R,orbit w (exchange sw z)) := rfl

#print axioms exchange_point
#print axioms exchange_respects
#print axioms exchangeSpace
end PC3461.Global
end
