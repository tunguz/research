import Turns.CubeBasic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Proper rotations on six signed rays

Each of the four body diagonals has a distinguished endpoint whose coordinates
multiply to one. A permutation of these endpoints prescribes a signed permutation
of the axes up to simultaneous negation. Its proper lift has sign product equal
to the parity of the axis permutation.
-/

namespace Turns.Cube

abbrev Ray := Fin 3 × Bool

/-- Choose on each body diagonal the vertex whose coordinates multiply to one. -/
def vertex (d : Fin 4) (i : Fin 3) : ℤˣ :=
  if d = 0 ∨ d = i.succ then 1 else -1

private lemma vertex_pair (d e : Fin 4) (i : Fin 3) :
    vertex d i * vertex e i = if d = e ∨ d = flip i e then 1 else -1 := by
  revert d e i
  decide +kernel

private lemma vertex_prod (d : Fin 4) : ∏ i, vertex d i = 1 := by
  rw [Fin.prod_univ_three]
  revert d
  decide +kernel

private lemma vertex_perm (g : G) (d : Fin 4) (i : Fin 3) :
    vertex (g d) (axes g i) * vertex (g 0) (axes g i) = vertex d i := by
  rw [vertex_pair, ← conj_flip, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp [flip_zero, vertex]

/-- Coefficient of the image of the positive `i`-th unit vector along its new axis. -/
def coeff (g : G) (i : Fin 3) : ℤˣ :=
  (axes g).sign * vertex (g 0) (axes g i)

@[simp] lemma coeff_one (i : Fin 3) : coeff 1 i = 1 := by
  simp [coeff, vertex]

lemma coeff_mul (g h : G) (i : Fin 3) :
    coeff (g * h) i = coeff g (axes h i) * coeff h i := by
  simp only [coeff, map_mul, Equiv.Perm.mul_apply]
  rw [mul_mul_mul_comm _ (vertex _ _), ← vertex_perm g (h 0) (axes h i)]
  rw [mul_left_comm (vertex (g 0) _), Int.units_mul_self, mul_one]

/-- The signs compensate exactly for the parity of the permutation of axes. -/
lemma coeff_prod (g : G) : ∏ i, coeff g i = (axes g).sign := by
  unfold coeff
  rw [Finset.prod_mul_distrib, Equiv.prod_comp, vertex_prod, mul_one,
    Fin.prod_univ_three, Int.units_mul_self, one_mul]

lemma rotate_vertex (g : G) (d : Fin 4) (i : Fin 3) :
    coeff g i * vertex d i = (axes g).sign * vertex (g d) (axes g i) := by
  rw [coeff, mul_assoc, ← vertex_perm g d i,
      mul_left_comm (vertex (g 0) _), Int.units_mul_self, mul_one]

/-- Proper rotation of signed rays, with `true` denoting the positive direction. -/
def rotate (g : G) (u : Ray) : Ray :=
  (axes g u.1, if coeff g u.1 = 1 then u.2 else !u.2)

@[simp] lemma rotate_fst (g : G) (u : Ray) : (rotate g u).1 = axes g u.1 := rfl

@[simp] lemma rotate_one (u : Ray) : rotate 1 u = u := by
  simp [rotate]

lemma rotate_mul (g h : G) (u : Ray) :
    rotate (g * h) u = rotate g (rotate h u) := by
  simp only [rotate, map_mul, Equiv.Perm.mul_apply, coeff_mul]
  rcases Int.units_eq_one_or (coeff g (axes h u.1)) with e | e <;>
    rcases Int.units_eq_one_or (coeff h u.1) with f | f <;> simp [e, f]

lemma rotate_flip (i : Fin 3) (u : Ray) :
    rotate (flip i) u = (u.1, if i = u.1 then u.2 else !u.2) := by
  by_cases h : i = u.1 <;> simp [rotate, coeff, axes_flip, vertex, flip_zero, h]

/-- On perpendicular rays the two signs can be changed independently by the
Klein subgroup. -/
lemma rotate_signs {i j : Fin 3} (h : i ≠ j) (s t s' t' : Bool) :
    ∃ g : G, axes g = 1 ∧ rotate g (i, s) = (i, s') ∧ rotate g (j, t) = (j, t') := by
  refine ⟨(if s = s' then 1 else flip j) * (if t = t' then 1 else flip i), ?_⟩
  rw [map_mul, rotate_mul, rotate_mul]
  cases s <;> cases t <;> cases s' <;> cases t' <;>
    simp [rotate_flip, axes_flip, h, Ne.symm h]

/-- An ordered perpendicular pair. -/
abbrev Turn := { p : Ray × Ray // p.1.1 ≠ p.2.1 }

lemma card_turn : Fintype.card Turn = 24 := by decide +kernel

def rotateTurn (g : G) (p : Turn) : Turn :=
  ⟨(rotate g p.1.1, rotate g p.1.2), (axes g).injective.ne p.2⟩

private lemma axis_pair {i j k l : Fin 3} (h : i ≠ j) (h' : k ≠ l) :
    ∃ g : G, axes g i = k ∧ axes g j = l := by
  let a := Equiv.swap i k
  have hi : a i = k := Equiv.swap_apply_left _ _
  have hj : k ≠ a j := hi ▸ a.injective.ne h
  refine ⟨liftAxes (Equiv.swap (a j) l * a), ?_⟩
  simp [axes_lift, hi, Equiv.swap_apply_of_ne_of_ne hj h']

/-- Ordered perpendicular pairs form a free and transitive orbit. -/
lemma rotateTurn_bijective (p : Turn) : Function.Bijective (fun g => rotateTurn g p) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, card_group.trans card_turn.symm⟩
  rcases p with ⟨⟨⟨i,s⟩,⟨j,t⟩⟩,h⟩
  rintro ⟨⟨⟨k,s'⟩,⟨l,t'⟩⟩,h'⟩
  obtain ⟨g, hi, hj⟩ := axis_pair (i := i) (j := j) (k := k) (l := l) h h'
  obtain ⟨a, _, hs, ht⟩ :=
    rotate_signs (i := k) (j := l) h' (rotate g (i,s)).2 (rotate g (j,t)).2 s' t'
  refine ⟨a * g, Subtype.ext ?_⟩
  change (rotate (a * g) (i,s), rotate (a * g) (j,t)) = ((k,s'),(l,t'))
  rw [rotate_mul, rotate_mul, ← hs, ← ht, ← hi, ← hj]
  rfl

lemma rotate_existsUnique {u v u' v' : Ray} (h : u.1 ≠ v.1) (h' : u'.1 ≠ v'.1) :
    ∃! g : G, rotate g u = u' ∧ rotate g v = v' := by
  simpa only [rotateTurn, Subtype.ext_iff, Prod.mk.injEq] using
    (rotateTurn_bijective ⟨(u,v),h⟩).existsUnique ⟨(u',v'),h'⟩

private lemma rotate_positive_iff (g : G) (i j : Fin 3) (s : ℤˣ) :
    rotate g (i,true) = (j, decide (s = 1)) ↔ axes g i = j ∧ coeff g i = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or (coeff g i) with h | h <;> simp [rotate, h]

private lemma perm_ext_two :
    ∀ p q : Equiv.Perm (Fin 3), p 0 = q 0 → p 1 = q 1 → p = q := by decide +kernel

/-- Every proper signed permutation of the three axes comes from exactly one
permutation of the four body diagonals. Two positive ray images suffice, since
the determinant prescribes the sign on the last axis. -/
lemma proper_existsUnique (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ)
    (hp : ∏ i, s i = p.sign) : ∃! g : G, axes g = p ∧ coeff g = s := by
  obtain ⟨g, ⟨h₀,h₁⟩,hu⟩ := rotate_existsUnique
    (u := (0,true)) (v := (1,true))
    (u' := (p 0, decide (s 0 = 1))) (v' := (p 1, decide (s 1 = 1)))
    (by decide) (p.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
  rw [rotate_positive_iff] at h₀ h₁
  have he := perm_ext_two _ _ h₀.1 h₁.1
  refine ⟨g, ⟨he, ?_⟩, ?_⟩
  · have h₂ : ∏ i, coeff g i = ∏ i, s i := by rw [coeff_prod, he, hp]
    rw [Fin.prod_univ_three, Fin.prod_univ_three, h₀.2, h₁.2] at h₂
    apply funext
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    exact ⟨h₀.2, h₁.2, mul_left_cancel h₂, fun i => Fin.elim0 i⟩
  · rintro a ⟨ha,hb⟩
    apply hu
    rw [rotate_positive_iff, rotate_positive_iff, ha, hb]
    simp

lemma rotation_ext {g h : G} (ha : axes g = axes h) (hc : coeff g = coeff h) : g = h :=
  (proper_existsUnique _ _ (coeff_prod h)).unique ⟨ha, hc⟩ ⟨rfl,rfl⟩

section Representation

variable {H : Type*} [Group H] (p : H →* Equiv.Perm (Fin 3)) (s : H → Fin 3 → ℤˣ)
  (hp : ∀ a, ∏ i, s a i = (p a).sign)
  (hm : ∀ a b i, s (a * b) i = s a (p b i) * s b i)

/-- Convert a group action by proper signed permutations into the corresponding
homomorphism on body diagonals. -/
noncomputable def rotationHom : H →* G :=
  MonoidHom.mk' (fun a => (proper_existsUnique _ _ (hp a)).exists.choose) (by
    intro a b
    have spec := fun x => (proper_existsUnique _ _ (hp x)).exists.choose_spec
    apply rotation_ext
    · rw [(spec _).1, map_mul, map_mul, (spec _).1, (spec _).1]
    · funext i
      rw [(spec _).2, hm, coeff_mul, (spec _).1, (spec _).2, (spec _).2])

@[simp] lemma axes_rotationHom (a : H) : axes (rotationHom p s hp hm a) = p a :=
  (proper_existsUnique _ _ (hp a)).exists.choose_spec.1

@[simp] lemma coeff_rotationHom (a : H) : coeff (rotationHom p s hp hm a) = s a :=
  (proper_existsUnique _ _ (hp a)).exists.choose_spec.2

lemma rotationHom_injective
    (hf : ∀ a b, p a = p b → s a = s b → a = b) :
    Function.Injective (rotationHom p s hp hm) := by
  intro a b h
  apply hf
  · simpa using congrArg axes h
  · simpa using congrArg coeff h

end Representation

/-- The permutation representation on all six signed rays. -/
def rayPerm : G →* Equiv.Perm Ray where
  toFun g :=
    { toFun := rotate g
      invFun := rotate g⁻¹
      left_inv u := by rw [← rotate_mul, inv_mul_cancel, rotate_one]
      right_inv u := by rw [← rotate_mul, mul_inv_cancel, rotate_one] }
  map_one' := Equiv.Perm.ext rotate_one
  map_mul' g h := Equiv.Perm.ext (rotate_mul g h)

@[simp] lemma rayPerm_apply (g : G) (u : Ray) : rayPerm g u = rotate g u := rfl

lemma rayPerm_injective : Function.Injective rayPerm := by
  intro g h he
  apply (rotateTurn_bijective ⟨((0,true),(1,true)), by decide⟩).injective
  apply Subtype.ext
  simp only [rotateTurn, ← rayPerm_apply, he]

end Turns.Cube
