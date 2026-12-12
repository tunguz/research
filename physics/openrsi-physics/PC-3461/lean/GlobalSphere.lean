import GlobalDescent
import DiskRods

/- The compact angular quotient in complex coordinates. The deck
action is a genuine free action and the projection a covering map. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry LensTorus

abbrev S3 := ↥LensTorus.Sphere

def rotateS (θ : Torus) (z : S3) : S3 := ⟨rotate θ z,rotate_mem θ z.property⟩

instance action : AddAction Torus S3 where
  vadd := rotateS
  zero_vadd z := Subtype.ext (rotate_zero z)
  add_vadd θ η z := Subtype.ext (rotate_add θ η z)

instance actionCont : ContinuousConstVAdd Torus S3 where
  continuous_const_vadd θ := by
    apply Continuous.subtype_mk
    change Continuous (fun z : S3 => rotate θ z.val)
    unfold rotate
    fun_prop

instance localCompact : LocallyCompactSpace S3 := by
  have cl : IsClosed LensTorus.Sphere := isClosed_eq (by fun_prop) continuous_const
  exact cl.locallyCompactSpace

variable {n m : ℕ} [NeZero n] [NeZero m]

abbrev deckSetoid (q : (ZMod n)ˣ) := AddAction.orbitRel (deck q) S3
abbrev Horizon (q : (ZMod n)ˣ) := Quotient (deckSetoid q)
def orbit (q : (ZMod n)ˣ) (z : S3) : Horizon q := Quotient.mk _ z
abbrev Spacetime (q : (ZMod n)ˣ) := ℝ × ℝ × Horizon q

instance deckFinite (q : (ZMod n)ˣ) : Finite (deck q) :=
  Nat.finite_of_card_ne_zero ((order q).trans_ne (NeZero.ne n))

instance deckCont (q : (ZMod n)ˣ) : ContinuousConstVAdd (deck q) S3 where
  continuous_const_vadd θ := continuous_const_vadd (θ.val : Torus)

instance deckFree (q : (ZMod n)ˣ) : IsCancelVAdd (deck q) S3 where
  right_cancel' _ _ z eq := deck_free q z z.property (congrArg Subtype.val eq)

theorem covering (q : (ZMod n)ˣ) : IsCoveringMap (orbit q) :=
  (show IsAddQuotientCoveringMap (orbit q) (deck q) from isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd).isCoveringMap

theorem orbit_surj (q : (ZMod n)ˣ) : Function.Surjective (orbit q) :=
  Quotient.mk_surjective

theorem orbit_eq (q : (ZMod n)ˣ) (z w : S3) :
    orbit q z = orbit q w ↔ ∃ θ ∈ deck q, rotateS θ z = w := by
  rw [eq_comm,orbit,orbit,Quotient.eq]
  change (∃ θ : deck q, θ +ᵥ z = w) ↔ _
  exact ⟨fun ⟨θ,e⟩ => ⟨θ,θ.property,e⟩,fun ⟨θ,hθ,e⟩ => ⟨⟨θ,hθ⟩,e⟩⟩

theorem orbit_cont (q : (ZMod n)ˣ) : Continuous (orbit q) :=
  (covering q).continuous

def coord (z : S3) : ℝ := ‖z.val.1‖^2 - ‖z.val.2‖^2

theorem coord_cont : Continuous coord := by unfold coord; fun_prop

@[simp] theorem coord_rotate (θ : Torus) (z : S3) : coord (rotateS θ z) = coord z := by
  simp [coord,rotateS,rotate]

def radialCoord (q : (ZMod n)ˣ) : Horizon q → ℝ :=
  Quotient.lift coord (by
    intro z w hw
    obtain ⟨θ,_,rfl⟩ := (orbit_eq q z w).mp (Quotient.sound hw)
    exact (coord_rotate θ z).symm)

def radius (q : (ZMod n)ˣ) (y : Spacetime q) := (radialCoord q y.2.2)^2

theorem radius_cont (q : (ZMod n)ˣ) : Continuous (radius q) := by
  have hc : Continuous (radialCoord q) := continuous_quot_lift _ coord_cont
  unfold radius
  fun_prop

#print axioms covering
#print axioms orbit_eq
#print axioms radius_cont
end PC3461.Global
end
