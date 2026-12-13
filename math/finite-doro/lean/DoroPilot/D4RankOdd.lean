import DoroPilot.D4RankShift
import DoroPilot.D4RankSymmetry
import DoroPilot.D4StepSymmetry

/-!
# Odd rank in the reflection coset

This computes the Dickson invariant on the elementary group and its
reflection coset directly. The proof works in every characteristic.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

open Module

private theorem odd_pair (a b : Vector F) (ha : form a = 1) (hb : form b = 1)
    (L : Vector F →ₗ[F] Vector F) (h : ∀ v, form (L v) = form v)
    (odd : Odd (finrank F (LinearMap.range (L - LinearMap.id)))) :
    Odd (finrank F (LinearMap.range
      ((symmetry a).comp ((symmetry b).comp L) - LinearMap.id))) := by
  have e := rank_symmetry hb h (M := (symmetry b).comp L) (fun _ => rfl)
  have iso : ∀ v, form ((symmetry b).comp L v) = form v := fun v =>
    (symmetry_form hb _).trans (h v)
  have d := rank_symmetry ha iso (M := (symmetry a).comp ((symmetry b).comp L)) (fun _ => rfl)
  rw [Nat.odd_iff] at odd ⊢
  omega

private def OddAction (p : Equiv.Perm (Vector F)) : Prop :=
  ∃ L : Vector F →ₗ[F] Vector F, (∀ v, L v = (p * signedSwap F) v) ∧
    (∀ v, form (L v) = form v) ∧ Odd (finrank F (LinearMap.range (L - LinearMap.id)))

private theorem odd_action_step (i j : Fin 8) (t : F)
    (p : Equiv.Perm (Vector F)) (hp : OddAction p) : OddAction (stepPerm i j t * p) := by
  by_cases h : i.val % 4 = j.val % 4
  · have e : stepPerm i j t = 1 := Equiv.ext fun x => by
      change step i j t x = x
      simp [step, h]
    rwa [e, one_mul]
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := step_four_symmetries i j t h
  obtain ⟨L,eq,iso,odd⟩ := hp
  let M := (symmetry c).comp ((symmetry d).comp L)
  have isoM : ∀ v, form (M v) = form v := fun v =>
    (symmetry_form hc _).trans ((symmetry_form hd _).trans (iso v))
  refine ⟨(symmetry a).comp ((symmetry b).comp M), ?_, ?_,
    odd_pair a b ha hb M isoM (odd_pair c d hc hd L iso odd)⟩
  · intro v
    rw [mul_assoc]
    change symmetry a (symmetry b (symmetry c (symmetry d (L v)))) = step i j t _
    rw [e, eq]
  · intro v
    exact (symmetry_form ha _).trans ((symmetry_form hb _).trans (isoM v))

private theorem odd_action (p : Equiv.Perm (Vector F)) (hp : p ∈ elementary F) : OddAction p := by
  induction hp using Subgroup.closure_induction_left with
  | one =>
    have hu : form (base : Vector F) = 1 := by simp [form, base]
    refine ⟨symmetry base, fun v => by rw [one_mul, symmetry_base], symmetry_form hu, ?_⟩
    have r := rank_symmetry hu (L := LinearMap.id) (M := symmetry base)
        (fun _ => rfl) (fun _ => rfl)
    have z : finrank F (LinearMap.range ((LinearMap.id : Vector F →ₗ[F] Vector F) - LinearMap.id)) = 0 := by
      rw [sub_self, LinearMap.range_zero, finrank_bot]
    rw [z] at r
    rw [Nat.odd_iff]
    omega
  | mul_left x hx p _ ih =>
    obtain ⟨i,j,t,rfl⟩ := hx
    exact odd_action_step i j t p ih
  | inv_mul_cancel x hx p _ ih =>
    obtain ⟨i,j,t,rfl⟩ := hx
    have inv : (stepPerm i j t)⁻¹ = stepPerm i j (-t) := Equiv.ext fun _ => rfl
    rw [inv]
    exact odd_action_step i j (-t) p ih

/-- The rank of a member of the reflection coset minus the identity is odd. -/
theorem coset_rank_odd (x : elementary F) : Odd (rankShift x) := by
  obtain ⟨L,h,_,odd⟩ := odd_action x.val x.property
  rwa [rankShift_eq x L h]

end Doro.D4
