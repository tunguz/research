import DoroPilot.D4DiagramFrame

/-!
# A second class of involutions in the graph coset

Twist the graph reflection by an involution in the central root SL₂.
Against the product of the three outer Weyl representatives this has a
commutator fixed by the graph rotation whose cube is nontrivial.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

def pinnedWeyl (F : Type*) [Field F] (n : Node) : elementary F :=
  pinRoot n false 1 * pinRoot n true (-1) * pinRoot n false 1

private def outerWord (F : Type*) [Field F] : elementary F :=
  pinnedWeyl F .a * pinnedWeyl F .b * pinnedWeyl F .c

private abbrev proj (F : Type*) [Field F] := QuotientGroup.mk' (scalarSubgroup F)

private def weylAction (n : Node) (x : Vector F) : Vector F :=
  match n with
  | .central => ![x 0,x 2,-x 1,x 3,x 4,x 6,-x 5,x 7]
  | .a => ![x 0,x 1,x 7,-x 6,x 4,x 5,x 3,-x 2]
  | .b => ![-x 1,x 0,x 2,x 3,-x 5,x 4,x 6,x 7]
  | .c => ![x 5,-x 4,x 2,x 3,x 1,-x 0,x 6,x 7]

private theorem weyl_apply (n : Node) (x : Vector F) :
    (pinnedWeyl F n).val x = weylAction n x := by
  funext k
  cases n <;> fin_cases k <;> simp [weylAction, pinnedWeyl,pinRoot,pinPair,root,stepPerm,step,
    mate, Fin.reduceFinMk, Equiv.Perm.mul_apply]

private theorem mul_act (a b : elementary F) (x : Vector F) :
    (a*b).val x = a.val (b.val x) := rfl

private theorem weyl_commute (i j : Fin 3) :
    Commute (pinnedWeyl F (outerNode i)) (pinnedWeyl F (outerNode j)) := by
  unfold Commute SemiconjBy
  apply Subtype.ext
  apply Equiv.ext
  intro x
  simp only [mul_act,weyl_apply]
  fin_cases i <;> fin_cases j <;> simp [outerNode, weylAction]

private theorem map_pin (n : Node) (o : Bool) (t : F) :
    proj F (pinRoot n o t) = projectivePin n o t := rfl

private theorem rotate_weyl (n : Node) :
    graphRotation F (proj F (pinnedWeyl F n)) = proj F (pinnedWeyl F n.rotate) := by
  simp only [pinnedWeyl, map_mul]
  simp only [map_pin, graphRotation_pin]

private theorem reflect_weyl (n : Node) :
    graphReflection F (proj F (pinnedWeyl F n)) = proj F (pinnedWeyl F n.swap) := by
  simp only [pinnedWeyl, map_mul]
  simp only [map_pin, graphReflection_pin]

private theorem fixed_outer (F : Type*) [Field F] :
    graphRotation F (proj F (outerWord F)) = proj F (outerWord F) ∧
    graphReflection F (proj F (outerWord F)) = proj F (outerWord F) := by
  have ab : Commute (pinnedWeyl F .a) (pinnedWeyl F .b) := weyl_commute 0 1
  have ac : Commute (pinnedWeyl F .a) (pinnedWeyl F .c) := weyl_commute 0 2
  have bc : Commute (pinnedWeyl F .b) (pinnedWeyl F .c) := weyl_commute 1 2
  constructor
  · simp only [outerWord, map_mul, rotate_weyl, Node.rotate]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (ab.mul_right ac).symm.eq, mul_assoc]
  · simp only [outerWord, map_mul, reflect_weyl, Node.swap]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_assoc, bc.symm.eq, mul_assoc]

private theorem cube_sign (g : elementary F) (h : (proj F g) ^ 3 = 1) (v : Vector F) :
    g.val (g.val (g.val v)) = v ∨ g.val (g.val (g.val v)) = -v := by
  rw [← map_pow] at h
  have hh : g^3 ∈ scalarSubgroup F := (QuotientGroup.eq_one_iff _).mp h
  rw [pow_succ, pow_two] at hh
  exact hh.imp (fun a => a v) (fun a => a v)

private theorem outer_apply (x : Vector F) :
    (outerWord F).val x = ![x 4,x 5,x 7,-x 6,x 0,x 1,x 3,-x 2] := by
  simp [outerWord,Equiv.Perm.mul_apply,weyl_apply,weylAction]

private theorem outer_inv (x : Vector F) :
    ((outerWord F)⁻¹).val x = ![x 4,x 5,-x 7,x 6,x 0,x 1,-x 3,x 2] := by
  apply (outerWord F).val.injective
  change (outerWord F).val ((outerWord F).val.symm x) = _
  rw [Equiv.apply_symm_apply,outer_apply]
  funext k
  fin_cases k <;> simp

/-- The toral element h₂(−1) twisting the reflection in odd characteristic. -/
def centralToralTwist (F : Type*) [Field F] : Projective F :=
  (QuotientGroup.mk' (scalarSubgroup F)) ((pinnedWeyl F .central)^2)

private theorem toral_square (F : Type*) [Field F] :
    (pinnedWeyl F .central)^2 * (pinnedWeyl F .central)^2 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let w := (pinnedWeyl F .central).val
  change w (w (w (w x))) = x
  funext k
  fin_cases k <;> simp [w, weyl_apply, weylAction]

private def twistWord (u : elementary F) := (outerWord F)⁻¹ * u * outerWord F * u⁻¹

private theorem twist_square_apply (w : elementary F) (h : w^2 * w^2 = 1) (x : Vector F) :
    (twistWord (w^2)).val x =
    ((outerWord F)⁻¹).val (w.val (w.val ((outerWord F).val (w.val (w.val x))))) := by
  unfold twistWord
  rw [inv_eq_of_mul_eq_one_right h, pow_two]
  rfl

private theorem toral_test (x : Vector F) :
    (twistWord ((pinnedWeyl F .central)^2)).val x 0 = x 0 ∧
    (twistWord ((pinnedWeyl F .central)^2)).val x 2 = -x 2 := by
  rw [twist_square_apply _ (toral_square F)]
  have w0 (v : Vector F) : (pinnedWeyl F .central).val v 0 = v 0 := by
    rw [weyl_apply]; rfl
  have w2 (v : Vector F) : (pinnedWeyl F .central).val v 2 = -v 1 := by
    rw [weyl_apply]; rfl
  have w1 (v : Vector F) : (pinnedWeyl F .central).val v 1 = v 2 := by
    rw [weyl_apply]; rfl
  have w4 (v : Vector F) : (pinnedWeyl F .central).val v 4 = v 4 := by
    rw [weyl_apply]; rfl
  have w7 (v : Vector F) : (pinnedWeyl F .central).val v 7 = v 7 := by
    rw [weyl_apply]; rfl
  have i0 (v : Vector F) : ((outerWord F)⁻¹).val v 0 = v 4 := by rw [outer_inv]; rfl
  have i2 (v : Vector F) : ((outerWord F)⁻¹).val v 2 = -v 7 := by rw [outer_inv]; rfl
  have a4 (v : Vector F) : (outerWord F).val v 4 = v 0 := by rw [outer_apply]; rfl
  have a7 (v : Vector F) : (outerWord F).val v 7 = -v 2 := by rw [outer_apply]; rfl
  simp only [i0,i2,w0,w1,w2,w4,w7,a4,a7,neg_neg,and_self]

private theorem root_test (x : Vector F) :
    (twistWord (pinRoot .central false 1)).val x 1 = x 1 - x 2 ∧
    (twistWord (pinRoot .central false 1)).val x 2 = x 2 := by
  have root_apply (y : Vector F) : (pinRoot .central false 1).val y = step 1 2 1 y := rfl
  have root_inv (y : Vector F) : ((pinRoot .central false 1)⁻¹).val y = step 1 2 (-1) y := rfl
  simp only [twistWord,mul_act,outer_inv,outer_apply,root_apply,root_inv]
  simp [step,mate]
  ring

private theorem bad_twist (F : Type*) [Field F] :
    ∃ u : elementary F, graphRotation F (proj F u) = proj F u ∧
      graphReflection F (proj F u) = proj F u ∧ u*u = 1 ∧
      (proj F (twistWord u))^3 ≠ 1 := by
  let v : Vector F := ![1,0,1,0,0,0,0,0]
  by_cases h : (2 : F) = 0
  · refine ⟨pinRoot .central false 1, graphRotation_pin .central false 1,
      graphReflection_pin .central false 1, ?_, ?_⟩
    · apply Subtype.ext
      apply Equiv.ext
      intro x
      exact (step_add 1 2 1 1 x).trans (by rw [← one_add_one_eq_two] at h; rw [h,step_zero]; rfl)
    · intro hc
      have ne : (3 : F) ≠ 0 := by
        rw [show (3:F) = 2+1 by ring, h, zero_add]
        exact one_ne_zero
      rcases cube_sign _ hc v with a|a <;>
        have e := congrFun a 1 <;>
        simp only [(root_test _).1, (root_test _).2, Pi.neg_apply] at e <;>
        apply ne <;> norm_num [v] at e <;> exact e
  · refine ⟨(pinnedWeyl F .central)^2, ?_, ?_, ?_, ?_⟩
    · rw [map_pow, map_pow, rotate_weyl]; rfl
    · rw [map_pow, map_pow, reflect_weyl]; rfl
    · exact toral_square F
    · intro hc
      apply h
      rcases cube_sign _ hc v with a|a
      · have e := congrFun a 2
        simp only [(toral_test _).2, neg_neg] at e
        norm_num [v] at e
        linear_combination -e
      · have e := congrFun a 0
        simp only [(toral_test _).1, Pi.neg_apply] at e
        norm_num [v] at e
        linear_combination e

/-- A concrete involution in the graph coset, with a commutator of noncubic
order fixed by the standard rotation. This works over every field. -/
theorem twisted_graph_involution (F : Type*) [Field F] :
    ∃ b : MulAut (Projective F), (∃ u, b = MulAut.conj u * graphReflection F) ∧
      b*b = 1 ∧ ∃ x, graphRotation F (x⁻¹ * b x) = x⁻¹ * b x ∧ (x⁻¹ * b x)^3 ≠ 1 := by
  obtain ⟨u,hu,hs,ho,hc⟩ := bad_twist F
  let S := graphReflection F
  let j := MulAut.conj (proj F u)
  refine ⟨j*S, ⟨proj F u,rfl⟩, ?_, proj F (outerWord F), ?_, ?_⟩
  · have comm : S * j = j * S := by
      ext x
      simp only [S, j, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hs]
    have ss : S*S = 1 := (graphFrame F).σ_sq
    have jj : j*j = 1 := by unfold j; rw [← map_mul, ← map_mul, ho, map_one, map_one]
    rw [mul_assoc, ← mul_assoc S, comm, mul_assoc _ S, ss, mul_one, jj]
  · simp only [S,j,MulAut.mul_apply,MulAut.conj_apply,(fixed_outer F).2,
      map_mul,map_inv,hu,(fixed_outer F).1]
  · simpa only [S,j,MulAut.mul_apply,MulAut.conj_apply,(fixed_outer F).2,
      twistWord,map_mul,map_inv,mul_assoc] using hc

end Doro.D4
