import DoroPilot.D4ProjectiveKernel
import DoroPilot.D4Transitivity

/-!
# The center of the split elementary orthogonal group

The stabilizer of the base norm-one vector has just its scalar line as fixed vectors.
Central elements therefore send the base vector to one of its two signs. Transitivity
and rigidity on the unit quadric identify the full center with the scalar subgroup.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private theorem vanish_at {v : Vector F} (i j : Fin 8) (h : i.val % 4 ≠ j.val % 4)
    (fixed : step i j 1 v = v) : v j = 0 := by
  simpa [step,h] using congrFun fixed i

private theorem form_elementary (g : elementary F) (v : Vector F) (hv : form v = 1) :
    form (g.val v) = 1 := by
  let m : Zorn.NormOne F := ⟨matrixOf v, (norm_matrixOf v).trans hv⟩
  have hn := (onUnit g m).property
  simpa only [onUnit,m,norm_matrixOf,coords_matrixOf] using hn

private theorem base_signed_of_central (g : elementary F) (hg : g ∈ Subgroup.center (elementary F)) :
    g.val base = base ∨ g.val base = -base := by
  let v := g.val base
  have stable (k : elementary F) (hb : k.val base = base) : k.val v = v := by
    change (k*g).val base = g.val base
    rw [Subgroup.mem_center_iff.mp hg k]
    exact congrArg g.val hb
  have vanish (i j : Fin 8) (distinct : i.val % 4 ≠ j.val % 4)
      (fixed : step i j 1 (base : Vector F) = base) : v j = 0 :=
    vanish_at i j distinct (stable (root i j 1) fixed)
  have h1 : v 1 = 0 := by
    apply vanish 2 1 (by decide); funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk]
  have h2 : v 2 = 0 := by
    apply vanish 1 2 (by decide); funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk]
  have h3 : v 3 = 0 := by
    apply vanish 1 3 (by decide); funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk]
  have h5 : v 5 = 0 := by
    apply vanish 2 5 (by decide); funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk]
  have h6 : v 6 = 0 := by
    apply vanish 1 6 (by decide); funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk]
  have h7 : v 7 = 0 := by
    apply vanish 1 7 (by decide); funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk]
  have hpair := stable (root 1 0 1 * root 1 4 (-1)) (by
    change step 1 0 1 (step 1 4 (-1) base) = base
    funext k; fin_cases k <;> norm_num [step,base,mate,Fin.reduceFinMk])
  have hcoord := congrFun hpair 1
  change step 1 0 1 (step 1 4 (-1) v) 1 = v 1 at hcoord
  norm_num [step,mate,Fin.reduceFinMk,h5,h1] at hcoord
  have eq : v 0 = v 4 := by linear_combination hcoord
  have hnorm : form v = 1 := form_elementary g base (by simp [form,base])
  have hsq : (v 0)^2 = 1 := by simpa [form,h1,h2,h3,← eq,pow_two] using hnorm
  change v = base ∨ v = -base
  rcases sq_eq_one_iff.mp hsq with p | n
  · left; funext j; fin_cases j <;> simp [base,h1,h2,h3,h5,h6,h7,←eq,p]
  · right; funext j; fin_cases j <;> simp [base,h1,h2,h3,h5,h6,h7,←eq,n]

/-- The center consists precisely of scalar signs, uniformly in the characteristic. -/
theorem center_eq_scalarSubgroup (F : Type*) [Field F] :
    Subgroup.center (elementary F) = scalarSubgroup F := by
  apply le_antisymm
  · intro g hg
    apply (signed_unit_action_iff g).mp
    intro x hx
    apply transitive_on_unit x hx (fun v => g.val v = v ∨ g.val v = -v)
      (base_signed_of_central g hg)
    intro i j t v hv
    have he := congrArg (fun k : elementary F => k.val v)
      (Subgroup.mem_center_iff.mp hg (root i j t))
    change step i j t (g.val v) = g.val (step i j t v) at he
    rcases hv with pos | neg
    · exact Or.inl (he.symm.trans (congrArg (step i j t) pos))
    · exact Or.inr (he.symm.trans ((congrArg (step i j t) neg).trans (step_neg i j t v)))
  · intro g hg
    apply Subgroup.mem_center_iff.mpr
    intro k
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change k.val (g.val x) = g.val (k.val x)
    rcases hg with pos | neg
    · rw [pos,pos]
    · rw [neg,neg]
      let f : Vector F →+ Vector F := AddMonoidHom.mk' k.val (elementary_map_add k)
      exact f.map_neg x

/-- The central quotient of the standard split elementary D₄ group is its faithful
permutation image on projective norm-one octonions. -/
noncomputable def centralQuotientEquivRange (F : Type*) [Field F] :
    (elementary F ⧸ Subgroup.center (elementary F)) ≃* (restrictPaige F).range :=
  (QuotientGroup.quotientMulEquivOfEq (center_eq_scalarSubgroup F)).trans (projectiveEquivRange F)

private def pairWeyl (i j : Fin 8) : elementary F :=
  root i j 1 * root j i (-1) * root i j 1

/-- The scalar −I as the product of squares of two Weyl representatives on disjoint
pairs of hyperbolic planes. -/
def negIdentity (F : Type*) [Field F] : elementary F :=
  (pairWeyl 0 1)^2 * (pairWeyl 2 3)^2

private theorem pairWeyl_square (second : Bool) (x : Vector F) (k : Fin 8) :
    let i : Fin 8 := if second then 2 else 0
    let j : Fin 8 := if second then 3 else 1
    ((pairWeyl i j)^2 : elementary F).val x k =
      if (decide (2 ≤ k.val % 4)) = second then -x k else x k := by
  cases second <;> fin_cases k <;>
    simp [pairWeyl, pow_two, Equiv.Perm.mul_apply, root, stepPerm, step, mate, Fin.reduceFinMk] <;>
    ring

@[simp] theorem negIdentity_apply (x : Vector F) : (negIdentity F).val x = -x := by
  funext k
  change ((pairWeyl 0 1)^2 : elementary F).val (((pairWeyl 2 3)^2 : elementary F).val x) k = -x k
  rw [show ∀ y : Vector F, ((pairWeyl 0 1)^2 : elementary F).val y k = _ from
    fun y => pairWeyl_square false y k]
  rw [show ((pairWeyl 2 3)^2 : elementary F).val x k = _ from pairWeyl_square true x k]
  split_ifs <;> simp_all

/-- The two scalar signs occur in the vector group. They coincide in characteristic two. -/
theorem mem_center_iff_scalar (g : elementary F) :
    g ∈ Subgroup.center (elementary F) ↔ g = 1 ∨ g = negIdentity F := by
  rw [center_eq_scalarSubgroup]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (Equiv.ext h))
    · exact Or.inr (Subtype.ext (Equiv.ext fun x => (h x).trans (negIdentity_apply x).symm))
  · rintro (rfl | rfl)
    · exact Or.inl (fun _ => rfl)
    · exact Or.inr negIdentity_apply

theorem negIdentity_eq_one_iff (F : Type*) [Field F] : negIdentity F = 1 ↔ (2 : F) = 0 := by
  constructor
  · intro h
    have he := negIdentity_apply (base : Vector F)
    rw [h] at he
    have coord : (1 : F) = -1 := congrFun he 0
    linear_combination coord
  · intro h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rw [negIdentity_apply]
    funext i
    change -x i = x i
    linear_combination -(x i) * h

end Doro.D4
