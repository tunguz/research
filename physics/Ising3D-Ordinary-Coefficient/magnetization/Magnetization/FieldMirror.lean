import Ising.Shared.Criticality.InfraredBounds.Mirror
import Magnetization.FieldZ

/-!
# Reflection in the presence of a uniform field

The site term splits over the two halves of a reflection and contributes
one factor per half. The exponential kernel of Li, Li, Qi and Sun therefore
still applies. The boundary offsets enter only through their difference,
so the same factorization covers both reflected configurations.
-/

namespace Magnetization

open Ising3D
noncomputable section

variable {V : Type*} [DecidableEq V]

private lemma split_sites {θ : V → V} (hθ : Function.Involutive θ)
    {L A B : Finset V} (hL : ∀ x ∈ L, θ x ∉ L) (hA : A ⊆ L) (hB : B ⊆ L) :
    ∑ x ∈ L ∪ L.image θ, spin (A ∪ B.image θ) x =
      (∑ x ∈ L, spin A x) + ∑ x ∈ L, spin B x := by
  have hd : Disjoint L (L.image θ) := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact hL y hy hx
  rw [Finset.sum_union hd, Finset.sum_image hθ.injective.injOn]
  congr 1
  · exact Finset.sum_congr rfl fun x hx => by
      simp only [spin, mem_union_image_iff_left hL hB hx]
  · exact Finset.sum_congr rfl fun x hx => by
      simp only [spin, mem_union_image_iff_right hθ hL hA hx]

private lemma energy_congr {L : Finset V} {E : Finset (Sym2 V)}
    (he : ∀ e ∈ E, ∀ v ∈ e, v ∈ L) {f g : V → V → ℝ}
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x y = g x y) (S : Finset V) :
    ∑ e ∈ E, infraTerm f S e = ∑ e ∈ E, infraTerm g S e := by
  refine Finset.sum_congr rfl fun e h => ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hx := he _ h x (Sym2.mem_mk_left x y)
    have hy := he _ h y (Sym2.mem_mk_right x y)
    rw [infraTerm_mk, infraTerm_mk, hf x hx y hy, hf y hy x hx]

private def offsetSpin (p : V → ℝ) (S : Finset V) (x : V) := spin S x + p x

private def halfWeight (L C : Finset V) (E : Finset (Sym2 V)) (β h : ℝ)
    (f : V → V → ℝ) (p : V → ℝ) (S : Finset V) :=
  Real.exp (h * (∑ x ∈ L, spin S x) -
    β / 2 * ((∑ e ∈ E, infraTerm f S e) + ∑ x ∈ C, offsetSpin p S x ^ 2))

private lemma split_weights {θ : V → V} (hθ : Function.Involutive θ)
    {L : Finset V} (hL : ∀ x ∈ L, θ x ∉ L) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ L) {C : Finset V} (hC : C ⊆ L)
    (β h : ℝ) (g u v : V → V → ℝ) (p q : V → ℝ)
    (hu : ∀ x ∈ L, ∀ y ∈ L, g x y = u x y)
    (hv : ∀ x ∈ L, ∀ y ∈ L, g (θ x) (θ y) = v x y)
    (hpq : ∀ x ∈ C, (g x (θ x) - g (θ x) x) / 2 = p x - q x) :
    fieldZ (L ∪ L.image θ) (E ∪ E.image (Sym2.map θ) ∪ C.image fun x => s(x, θ x)) β h g =
      ∑ A ∈ L.powerset, ∑ B ∈ L.powerset,
        halfWeight L C E β h u p A * halfWeight L C E β h v q B *
          Real.exp (β * ∑ x ∈ C, offsetSpin p A x * offsetSpin q B x) := by
  rw [fieldZ, infra_sum_powerset_mirror θ hθ L hL]
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
  have ha := Finset.mem_powerset.mp hA
  have hb := Finset.mem_powerset.mp hB
  rw [split_sites hθ hL ha hb, infra_sum_infraTerm_mirror hθ hL hE hC g ha hb,
    energy_congr hE hu A, energy_congr (f := fun x y => g (θ x) (θ y)) hE hv B,
    halfWeight, halfWeight, ← Real.exp_add, ← Real.exp_add]
  have hc :
      (∑ x ∈ C, ((spin A x + (g x (θ x) - g (θ x) x) / 4) -
        (spin B x + (g (θ x) x - g x (θ x)) / 4)) ^ 2) =
      (∑ x ∈ C, offsetSpin p A x ^ 2) + (∑ x ∈ C, offsetSpin q B x ^ 2) -
        2 * ∑ x ∈ C, offsetSpin p A x * offsetSpin q B x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have e : (spin A x + (g x (θ x) - g (θ x) x) / 4) -
        (spin B x + (g (θ x) x - g x (θ x)) / 4) =
        offsetSpin p A x - offsetSpin q B x := by
      unfold offsetSpin
      linarith only [hpq x hx]
    rw [e]
    ring
  rw [hc]
  congr 1
  ring

/-- The uniform field is the same on the two reflected half-graphs. -/
theorem fieldZ_sq_le_mirror (θ : V → V) (hθ : Function.Involutive θ) (L : Finset V)
    (hL : ∀ x ∈ L, θ x ∉ L) (EL : Finset (Sym2 V)) (hEL : ∀ e ∈ EL, ∀ v ∈ e, v ∈ L)
    (C : Finset V) (hC : C ⊆ L) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (f : V → V → ℝ) :
    fieldZ (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x => s(x, θ x)) β h f ^ 2 ≤
      fieldZ (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x => s(x, θ x)) β h
          (infraMirrorPlus θ L f) *
        fieldZ (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x => s(x, θ x)) β h
          (infraMirrorMinus θ L f) := by
  let g := fun x y => f (θ x) (θ y)
  let p := fun x => (f x (θ x) - f (θ x) x) / 2
  let q := fun _ : V => (0 : ℝ)
  have h0 := split_weights hθ hL hEL hC β h f f g p q
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun x _ => (sub_zero (p x)).symm)
  have h1 := split_weights hθ hL hEL hC β h (infraMirrorPlus θ L f) f f p p
    (fun _ hx _ hy => infraMirrorPlus_left θ f hx hy)
    (fun _ hx _ hy => infraMirrorPlus_right hθ hL f hx hy) (by
      intro x hx
      obtain ⟨a, b⟩ := infraMirrorPlus_cross hθ hL f (hC hx)
      simp only [a, b, sub_self, zero_div])
  have h2 := split_weights hθ hL hEL hC β h (infraMirrorMinus θ L f) g g q q
    (fun _ hx _ hy => infraMirrorMinus_left θ f hx hy)
    (fun _ hx _ hy => infraMirrorMinus_right hθ hL f hx hy) (by
      intro x hx
      obtain ⟨a, b⟩ := infraMirrorMinus_cross hθ hL f (hC hx)
      simp only [a, b, sub_self, zero_div])
  rw [h0, h1, h2]
  exact infra_exp_kernel_cs L.powerset C (offsetSpin p) (offsetSpin q) hβ _ _

end
end Magnetization
