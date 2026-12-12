import SphereTurns
import PairResult

/- Descent of the rotation action with the effective angular parameters.
Joint continuity descends along the product of the two quotient maps. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open LensTorus Orbit Global
variable {n : ℕ} [NeZero n] (q : (ZMod n)ˣ)

theorem add (t d : Torus) (z : S3) : rotateS (t+d) z = rotateS t (rotateS d z) :=
  Subtype.ext (rotate_add t d z.val)

theorem respect (t : Torus) (z w : S3) (h : orbit q z = orbit q w) :
    orbit q (rotateS t z) = orbit q (rotateS t w) := by
  obtain ⟨d,hd,rfl⟩ := (orbit_eq q z w).mp h
  exact (orbit_eq q _ _).mpr ⟨d,hd,by rw [← add,← add,add_comm]⟩

def descend (t : Torus) : Horizon q → Horizon q :=
  Quotient.lift (fun z => orbit q (rotateS t z))
    (fun z w h => respect q t z w (Quotient.sound h))

def act (w : Torus) := descend q (Function.surjInv (surj q) w)

theorem act_eq (t : Torus) (z : S3) :
    act q (wind q t) (orbit q z) = orbit q (rotateS t z) := by
  let u := Function.surjInv (surj q) (wind q t)
  have hu : wind q u = wind q t := Function.surjInv_eq (surj q) _
  have rel : t-u ∈ deck q := by
    rw [← kernel,AddMonoidHom.mem_ker,map_sub,hu,sub_self]
  change orbit q (rotateS u z) = _
  exact (orbit_eq q _ _).mpr ⟨_,rel,by rw [← add,sub_add_cancel]⟩

instance motion : AddAction Torus (Horizon q) where
  vadd := act q
  zero_vadd y := by
    obtain ⟨z,rfl⟩ := orbit_surj q y
    change act q 0 (orbit q z) = _
    rw [← map_zero (wind q),act_eq]
    exact congrArg (orbit q) (Subtype.ext (rotate_zero z.val))
  add_vadd u w y := by
    obtain ⟨z,rfl⟩ := orbit_surj q y
    obtain ⟨s,rfl⟩ := surj q u
    obtain ⟨t,rfl⟩ := surj q w
    change act q (wind q s + wind q t) (orbit q z) = act q (wind q s) (act q (wind q t) (orbit q z))
    rw [← map_add,act_eq,act_eq,act_eq,add]

theorem acts (t : Torus) (z : S3) :
    wind q t +ᵥ orbit q z = orbit q (rotateS t z) := act_eq q t z

theorem joint : Continuous (fun x : Torus × Horizon q => x.1 +ᵥ x.2) := by
  have := compact
  let f := Prod.map (wind q) (orbit q)
  have cf : Continuous f := (turns_cont (P q) Q).prodMap (orbit_cont q)
  have onto : Function.Surjective f := (surj q).prodMap (orbit_surj q)
  have quot := cf.isClosedMap.isQuotientMap cf onto
  rw [quot.continuous_iff]
  have eq : (fun x : Torus × Horizon q => x.1 +ᵥ x.2) ∘ f =
      fun x => orbit q (rotateS x.1 x.2) := funext fun x => acts q _ _
  rw [eq]
  apply (orbit_cont q).comp
  apply Continuous.subtype_mk
  unfold rotate
  fun_prop

instance continuous : ContinuousVAdd Torus (Horizon q) := ⟨joint q⟩

theorem effective (t : Torus) (ht : ∀ y : Horizon q, t +ᵥ y = y) : t = 0 := by
  obtain ⟨s,rfl⟩ := surj q t
  have e := (ht (orbit q (initial 0))).symm
  rw [acts] at e
  obtain ⟨d,hd,eq⟩ := (orbit_eq q _ _).mp e
  obtain rfl := initial_free (by norm_num : (0:ℝ) ∈ J) eq
  rwa [← kernel] at hd

#print axioms respect
#print axioms acts
#print axioms joint
#print axioms effective
end PC3461.Spherical
end
