import DoroPilot.D4Action
import DoroPilot.PaigeNucleus

/-!
# The kernel on the projective unit quadric

An additive map fixing every sign class of norm-one vectors on the split
eight-dimensional quadratic space is a single scalar sign. The proof works over
every field and uses two hyperbolic pairs of the coordinate basis.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private theorem fix_direction (f : Vector F →+ Vector F)
    (h : ∀ x, form x = 1 → f x = x ∨ f x = -x)
    (b d : Vector F) (hn : ∃ i, b i ≠ 0) (hb : f b = b)
    (hp : form (b + d) = 1) (hm : form (b - d) = 1) : f d = d := by
  apply funext
  apply Zorn.cancel_two_signs b (f d) d hn
  · rcases h (b+d) hp with eq | eq
    · exact Or.inl (fun i => by simpa only [map_add,hb,Pi.add_apply] using congrFun eq i)
    · exact Or.inr (fun i => by simpa only [map_add,hb,Pi.add_apply,Pi.neg_apply] using congrFun eq i)
  · rcases h (b-d) hm with eq | eq
    · exact Or.inl (fun i => by simpa only [map_sub,hb,Pi.sub_apply] using congrFun eq i)
    · exact Or.inr (fun i => by simpa only [map_sub,hb,Pi.sub_apply,Pi.neg_apply] using congrFun eq i)

private theorem fix_all_of_fix_base (f : Vector F →+ Vector F)
    (h : ∀ x, form x = 1 → f x = x ∨ f x = -x) (hb : f base = base) :
    ∀ x, f x = x := by
  classical
  have hbase : ∃ i, (base : Vector F) i ≠ 0 := ⟨0, one_ne_zero⟩
  have other (i : Fin 8) (h0 : i ≠ 0) (h4 : i ≠ 4) (t : F) :
      f (Pi.single i t) = Pi.single i t := by
    apply fix_direction f h base _ hbase hb
    all_goals fin_cases i <;> first | contradiction |
      norm_num [base, form, Pi.single_apply, Fin.reduceFinMk]
  let b : Vector F := Pi.single 1 1 + Pi.single 5 1
  have hbn : ∃ i, b i ≠ 0 := ⟨1, by simp [b]⟩
  have hfix : f b = b := by
    dsimp only [b]
    rw [map_add, other 1 (by decide) (by decide), other 5 (by decide) (by decide)]
  have all (i : Fin 8) (t : F) : f (Pi.single i t) = Pi.single i t := by
    by_cases hspecial : i = 0 ∨ i = 4
    · apply fix_direction f h b _ hbn hfix
      all_goals rcases hspecial with rfl | rfl <;> norm_num [b,form,Pi.single_apply,Fin.reduceFinMk]
    · exact other i (fun eq => hspecial (Or.inl eq)) (fun eq => hspecial (Or.inr eq)) t
  intro x
  have he : (∑ i, Pi.single i (x i)) = x := by ext; simp
  rw [← he]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => all i (x i))

/-- The only additive maps that preserve every sign class on the norm-one quadric
are the two scalar signs. -/
theorem scalar_sign_of_projective_units (f : Vector F →+ Vector F)
    (h : ∀ x, form x = 1 → f x = x ∨ f x = -x) :
    (∀ x, f x = x) ∨ (∀ x, f x = -x) := by
  rcases h base (by simp [base,form]) with eq | eq
  · exact Or.inl (fix_all_of_fix_base f h eq)
  · have hh (x : Vector F) (hx : form x = 1) : (-f) x = x ∨ (-f) x = -x := by
      rcases h x hx with h1 | h2
      · exact Or.inr (by rw [AddMonoidHom.neg_apply,h1])
      · exact Or.inl (by rw [AddMonoidHom.neg_apply,h2,neg_neg])
    have hb : (-f) base = base := by rw [AddMonoidHom.neg_apply,eq,neg_neg]
    exact Or.inr fun x => neg_eq_iff_eq_neg.mp (fix_all_of_fix_base (-f) hh hb x)

/-- Every element of the elementary orthogonal group acts additively in its vector action. -/
theorem elementary_map_add (g : elementary F) (x y : Vector F) : g.val (x+y) = g.val x + g.val y := by
  have prop {p : Equiv.Perm (Vector F)} (hp : p ∈ elementary F) :
      ∀ a b, p (a+b) = p a + p b := by
    induction hp using Subgroup.closure_induction with
    | mem p h =>
      obtain ⟨i,j,t,rfl⟩ := h
      intro a b
      change step i j t (a+b) = step i j t a + step i j t b
      ext k
      simp only [step, Pi.add_apply]
      by_cases e : k = i <;> by_cases e' : k = mate j <;>
        by_cases h : i.val % 4 = j.val % 4 <;>
        simp only [h,e,e',if_true,if_false,Pi.add_apply] <;> (try split_ifs) <;> ring
    | one => intro a b; rfl
    | mul p q _ _ ep eq =>
      intro a b
      change p (q (a+b)) = p (q a) + p (q b)
      rw [eq,ep]
    | inv p _ ep =>
      intro a b
      apply p.injective
      simp [ep]
  exact prop g.property x y

/-- The kernel of the vector group's action on norm-one sign classes is precisely its
scalar subgroup. -/
theorem signed_unit_action_iff (g : elementary F) :
    (∀ x, form x = 1 → g.val x = x ∨ g.val x = -x) ↔
      (∀ x, g.val x = x) ∨ (∀ x, g.val x = -x) := by
  constructor
  · let f : Vector F →+ Vector F := AddMonoidHom.mk' g.val (elementary_map_add g)
    exact scalar_sign_of_projective_units f
  · rintro (h | h) x _
    · exact Or.inl (h x)
    · exact Or.inr (h x)

/-- The restriction to the actual Paige quotient loses just the scalar signs. -/
theorem restrictPaige_eq_one_iff (g : elementary F) :
    restrictPaige F g = 1 ↔ (∀ x, g.val x = x) ∨ (∀ x, g.val x = -x) := by
  refine ⟨?_, scalarSigns_fix g⟩
  intro he
  apply (signed_unit_action_iff g).mp
  intro x hx
  let m : Zorn.NormOne F := ⟨matrixOf x, (norm_matrixOf x).trans hx⟩
  have hp := Equiv.congr_fun he (Zorn.project m)
  change Zorn.project (onUnit g m) = Zorn.project m at hp
  rcases (Zorn.project_eq_iff _ _).mp hp with eq | eq
  · left
    have eqv := congrArg (fun u : Zorn.NormOne F => coords u.val) eq
    simpa only [m,onUnit,coords_matrixOf] using eqv
  · right
    have eqv := congrArg (fun u : Zorn.NormOne F => coords u.val) eq
    simpa only [m,onUnit,Zorn.sign,coords_neg,coords_matrixOf] using eqv

/-- Scalar signs viewed inside the split elementary orthogonal matrix group. -/
def scalarSubgroup (F : Type*) [Field F] : Subgroup (elementary F) where
  carrier := {g | (∀ x, g.val x = x) ∨ (∀ x, g.val x = -x)}
  one_mem' := Or.inl (fun _ => rfl)
  mul_mem' hg hh := (restrictPaige_eq_one_iff _).mp (by
    rw [map_mul,(restrictPaige_eq_one_iff _).mpr hg,(restrictPaige_eq_one_iff _).mpr hh,mul_one])
  inv_mem' hg := (restrictPaige_eq_one_iff _).mp (by
    rw [map_inv,(restrictPaige_eq_one_iff _).mpr hg,inv_one])

theorem ker_restrictPaige (F : Type*) [Field F] : (restrictPaige F).ker = scalarSubgroup F :=
  SetLike.ext (fun g => restrictPaige_eq_one_iff g)

instance (F : Type*) [Field F] : (scalarSubgroup F).Normal := by
  rw [← ker_restrictPaige]; infer_instance

/-- The standard quotient by scalar matrices, identified with its faithful permutation
action on the projective unit quadric. -/
noncomputable def projectiveEquivRange (F : Type*) [Field F] :
    (elementary F ⧸ scalarSubgroup F) ≃* (restrictPaige F).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_restrictPaige F).symm).trans
    (QuotientGroup.quotientKerEquivRange (restrictPaige F))

end Doro.D4
