import Turns.CycleRowOrbitLine
import Turns.CycleRowRoot
import Turns.Frobenius

/-!
# Cubing a rooted trace

A simultaneous inversion and a cyclic rotation act freely and transitively
on rays. At the two cuts of a three-block trace, rotate the blocks and
move the new first ray back to the root. Over characteristic three the
sum reduces to fixed points. A nontrivial rotation identifies a twisted
constant term with a one-dimensional closed-walk coefficient.
-/

namespace Turns.CycleRow
noncomputable section
open Walk AddMonoidAlgebra

variable {R : Type*} [CommRing R]

namespace Orbit

private lemma triple_zero [CharP R 3] (a : R) : a + (a + a) = 0 := by
  have h : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  rw [show a + (a + a) = 3*a from by ring, h, zero_mul]

private lemma vanish [CharP R 3] {ι : Type*} [DecidableEq ι]
    (g : ι → ι) (hg : ∀ i, g (g (g i)) = i)
    (f : ι → R) (hf : ∀ i, f (g i) = f i) (s : Finset ι)
    (hs : ∀ i ∈ s, g i ∈ s ∧ g i ≠ i) : ∑ i ∈ s, f i = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨i,hi⟩
    · simp [h]
    have hj := hs i hi
    have hk := hs _ hj.1
    have hki : g (g i) ≠ i := fun e => hj.2 ((congrArg g e).symm.trans (hg i))
    let t : Finset ι := {i,g i,g (g i)}
    have ht : t ⊆ s := by
      intro j hj'
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hj'
      rcases hj' with rfl | rfl | rfl
      · exact hi
      · exact hj.1
      · exact hk.1
    have hss : s \ t ⊂ s := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hi)).2 (by simp [t])
    have hsm : ∑ j ∈ s \ t, f j = 0 := by
      apply ih _ hss
      intro j hj'
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hj'
      have hh := hs j hm
      refine ⟨Finset.mem_sdiff.mpr ⟨hh.1, fun e => hn ?_⟩, hh.2⟩
      rw [← hg j]
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at e ⊢
      rcases e with e | e | e <;> simp [e, hg]
    rw [← Finset.sum_sdiff ht, hsm, zero_add]
    simp [t, hj.2.symm, hki.symm, hk.2.symm, hf, triple_zero]

private lemma orbit_sum [CharP R 3] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι) (hg : ∀ i, g (g (g i)) = i)
    (f : ι → R) (hf : ∀ i, f (g i) = f i) :
    ∑ i, f i = ∑ i : ι with g i = i, f i := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.filter (fun i => g i = i)))]
  refine (congrArg (· + _) (vanish g hg f hf _ ?_)).trans (zero_add _)
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hn
  exact ⟨fun e => hn (e.symm.trans ((congrArg g e).symm.trans (hg i))), hn⟩

private def spin (a : Ray) : Equiv.Perm Ray where
  toFun b := (b.1 - a.1, if a.2 then b.2 else !b.2)
  invFun b := (b.1 + a.1, if a.2 then b.2 else !b.2)
  left_inv := by rintro ⟨i,s⟩; cases a.2 <;> simp
  right_inv := by rintro ⟨i,s⟩; cases a.2 <;> simp

private def spinState (a : Ray) : Equiv.Perm State :=
  Equiv.prodCongr (spin a) (Equiv.refl _)

private def spinSite (a : Ray) : Site ≃+ Site where
  toFun p j := if a.2 then p (j + a.1) else -p (j + a.1)
  invFun p j := if a.2 then p (j - a.1) else -p (j - a.1)
  left_inv := by intro p; funext j; cases a.2 <;> simp
  right_inv := by intro p; funext j; cases a.2 <;> simp
  map_add' := by intro p q; funext j; cases a.2 <;> simp [add_comm]

private def act (a : Ray) : Laurent R ≃+* Laurent R := mapDomainRingEquiv R (spinSite a)

private lemma spin_step (a b : Ray) : spinSite a (step b) = step (spin a b) := by
  funext j
  revert a b j
  decide +kernel

omit [CommRing R] in
private lemma spin_rule (a u v : Ray) (A C M N : Mat R) :
    rule A C (cyclicTurns M N) (spin a u) (spin a v) =
      rule A C (cyclicTurns M N) u v := by
  have rev_spin : ∀ a u : Ray, rev (spin a u) = spin a (rev u) := by decide +kernel
  have axes_spin : ∀ a u v : Ray, (spin a v).1 = (spin a u).1 + 1 ↔ v.1 = u.1 + 1 := by
    decide +kernel
  simp only [rule, rev_spin, (spin a).injective.eq_iff, cyclicTurns, axes_spin]

private lemma equivariance (a : Ray) (A C M N : Mat R)
    (i j : State) (n : ℕ) :
    act a ((symbol (rule A C (cyclicTurns M N)) ^ n) i j) =
      (symbol (rule A C (cyclicTurns M N)) ^ n) (spinState a i) (spinState a j) := by
  induction n generalizing i with
  | zero => by_cases h : i = j <;> simp [(spinState a).injective.eq_iff, h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, map_sum]
    apply Fintype.sum_equiv (spinState a)
    intro k
    rw [map_mul, ih]
    congr 1
    change mapDomainRingEquiv R (spinSite a)
      (single (step i.1) (rule A C (cyclicTurns M N) i.1 k.1 i.2 k.2)) =
      single (step (spin a i.1)) (rule A C (cyclicTurns M N) (spin a i.1) (spin a k.1) i.2 k.2)
    rw [mapDomainRingEquiv_single, spin_step, spin_rule]

private lemma invariant (a : Ray) (f : Laurent R) : (act a f).coeff 0 = f.coeff 0 := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single p r =>
    simp only [act, mapDomainRingEquiv_single, coeff_single, Finsupp.single_apply]
    simp

private def plane : Site →+ ℤ where
  toFun p := p 0 + p 1 + p 2
  map_zero' := by simp
  map_add' := by intros; simp; ring

private def collapse : Laurent R →+* AddMonoidAlgebra R ℤ := mapDomainRingHom R plane

private lemma collapse_walk (T : Blocks R) (n : ℕ) (i j : State) (d : ℤ) :
    (collapse ((symbol T ^ n) i j)).coeff d = line T n i j d := by
  have hstep : ∀ a : Ray, plane (step a) = (if a.2 then 1 else -1) := by decide +kernel
  induction n generalizing i d with
  | zero =>
    rw [pow_zero, Matrix.one_apply, line]
    by_cases h : i = j
    · rw [ite_eq_left h, map_one, AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_apply]
      simp [h, eq_comm]
    · simp [h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, map_sum, line, coeff_sum]
    change (Finsupp.applyAddHom d : (ℤ →₀ R) →+ R) (∑ k : State,
      (collapse (symbol T i k * (symbol T ^ n) k j)).coeff) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    have hs : collapse (symbol T i k) = single (if i.1.2 then (1 : ℤ) else -1)
        (T i.1 k.1 i.2 k.2) := by simp [symbol, collapse, mapDomainRingHom_apply, hstep]
    rw [hs]
    simp only [Finsupp.applyAddHom_apply, coeff_single_mul_apply, ih]

private lemma act_add (a b : Fin 3) (x : Laurent R) :
    act (a,true) (act (b,true) x) = act (a + b,true) x := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p r =>
    simp only [act, mapDomainRingEquiv_single]
    congr 1
    funext j
    change p ((j + a) + b) = p (j + (a + b))
    rw [add_assoc]

private lemma act_zero (x : Laurent R) : act (0,true) x = x := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p r =>
    simp only [act, mapDomainRingEquiv_single]
    congr 1
    funext j
    change p (j + 0) = p j
    rw [add_zero]

/-- Twisted trilinear constant term. -/
private def tri (a : Fin 3) (x y z : Laurent R) : R :=
  (x * act (-a,true) y * act (a,true) z).coeff 0

private lemma tri_cycle (a : Fin 3) (x y z : Laurent R) :
    tri a x y z = tri a y z x := by
  have hc : a + a = -a := by revert a; decide
  unfold tri
  rw [← invariant (a,true), map_mul, map_mul, act_add, add_neg_cancel,
    act_zero, act_add, hc]
  congr 2
  ring

private lemma tri_add [CharP R 3] (a : Fin 3) (x y : Laurent R) :
    tri a (x+y) (x+y) (x+y) = tri a x x x + tri a y y y := by
  have hs : tri a (x+y) (x+y) (x+y) =
      tri a x x x + tri a y y y +
      (tri a x x y + (tri a x y x + tri a y x x)) +
      (tri a y y x + (tri a y x y + tri a x y y)) := by
    simp only [tri, map_add, mul_add, add_mul, coeff_add, Finsupp.add_apply]
    abel
  rw [hs, tri_cycle a x x y, tri_cycle a y x x, tri_cycle a x x y,
    tri_cycle a y y x, tri_cycle a x y y, tri_cycle a y y x,
    triple_zero, triple_zero, add_zero, add_zero]

private lemma plane_zero {a : Fin 3} (ha : a ≠ 0) (p : Site) :
    p + spinSite (-a,true) p + spinSite (a,true) p = 0 ↔ plane p = 0 := by
  have hm (j : Fin 3) :
      (p + spinSite (-a,true) p + spinSite (a,true) p) j = plane p := by
    change p j + p (j + -a) + p (j + a) = p 0 + p 1 + p 2
    have h : ∀ a j : Fin 3, a ≠ 0 →
        (j = 0 ∧ j + -a = 1 ∧ j + a = 2) ∨ (j = 0 ∧ j + -a = 2 ∧ j + a = 1) ∨
        (j = 1 ∧ j + -a = 0 ∧ j + a = 2) ∨ (j = 1 ∧ j + -a = 2 ∧ j + a = 0) ∨
        (j = 2 ∧ j + -a = 1 ∧ j + a = 0) ∨ (j = 2 ∧ j + -a = 0 ∧ j + a = 1) := by decide
    rcases h a j ha with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ <;>
      rw [f,g,e] <;> abel
  exact ⟨fun h => (hm 0).symm.trans (congrFun h 0), fun h => funext fun j => (hm j).trans h⟩

private lemma tri_fixed [CharP R 3] (a : Fin 3) (x : Laurent R) :
    tri a x x x =
      (if a = 0 then x.coeff 0 else (collapse x).coeff 0) ^ 3 := by
  by_cases ha : a = 0
  · subst a
    rw [tri, neg_zero, act_zero, ite_eq_left rfl, ← pow_two, ← pow_succ]
    exact coeff_zero_pow_prime x 3
  rw [ite_eq_right ha]
  induction x using induction_linear with
  | zero => simp [tri]
  | add x y hx hy =>
    rw [tri_add, hx, hy, map_add, coeff_add, Finsupp.add_apply, add_pow_char]
  | single p r =>
    simp only [tri, act, mapDomainRingEquiv_single, single_mul_single, coeff_single,
      Finsupp.single_apply, plane_zero ha, collapse, mapDomainRingHom_apply,
      mapDomain_single]
    split <;> ring

private abbrev Cuts := Fin 2 × State × State

private def rotate (x : Cuts) : Cuts :=
  let a := x.2.1.1
  (x.2.1.2, spinState a x.2.2, spinState a ((0,true),x.1))

private lemma rotate_thrice : ∀ x : Cuts, rotate (rotate (rotate x)) = x := by
  decide +kernel

private def fixed (p : Fin 3 × Fin 2) : Cuts :=
  (p.2, ((p.1,true),p.2), ((-p.1,true),p.2))

set_option maxHeartbeats 2000000 in
private lemma fixed_iff (x : Cuts) : rotate x = x ↔ fixed (x.2.1.1.1,x.1) = x := by
  have h : ∀ x : Cuts, (rotate x == x) = (fixed (x.2.1.1.1,x.1) == x) := by decide +kernel
  exact (beq_iff_eq.symm.trans (by rw [h])).trans beq_iff_eq

private def contribution (B : Matrix State State (Laurent R)) (x : Cuts) : R :=
  (B ((0,true),x.1) x.2.1 * B x.2.1 x.2.2 * B x.2.2 ((0,true),x.1)).coeff 0

private lemma invariant_contribution (A C M N : Mat R) (n : ℕ) (x : Cuts) :
    contribution (symbol (rule A C (cyclicTurns M N)) ^ n) (rotate x) =
    contribution (symbol (rule A C (cyclicTurns M N)) ^ n) x := by
  have h : ∀ i : State, spinState i.1 i = ((0,true),i.2) := by decide +kernel
  symm
  unfold contribution
  rw [← invariant x.2.1.1 (_ * _ * _), map_mul, map_mul,
    equivariance, equivariance, equivariance, h]
  unfold rotate
  dsimp
  congr 2
  ring

private lemma fixed_contribution [CharP R 3] (A C M N : Mat R) (n : ℕ) (p : Fin 3 × Fin 2) :
    contribution (symbol (rule A C (cyclicTurns M N)) ^ n) (fixed p) =
      (if p.1 = 0 then walks (rule A C (cyclicTurns M N)) n ((0,true),p.2) ((0,true),p.2) 0
       else line (rule A C (cyclicTurns M N)) n ((0,true),p.2) ((p.1,true),p.2) 0) ^ 3 := by
  let B := symbol (rule A C (cyclicTurns M N)) ^ n
  have h : contribution B (fixed p) =
      tri p.1 (B ((0,true),p.2) ((p.1,true),p.2))
        (B ((0,true),p.2) ((p.1,true),p.2)) (B ((0,true),p.2) ((p.1,true),p.2)) := by
    have h1 : ∀ a : Fin 3, ∀ i : Fin 2, spinState (-a,true) ((0,true),i) = ((a,true),i) := by decide
    have h2 : ∀ a : Fin 3, ∀ i : Fin 2, spinState (-a,true) ((a,true),i) = ((-a,true),i) := by decide
    have h3 : ∀ a : Fin 3, ∀ i : Fin 2, spinState (a,true) ((0,true),i) = ((-a,true),i) := by decide
    have h4 : ∀ a : Fin 3, ∀ i : Fin 2, spinState (a,true) ((a,true),i) = ((0,true),i) := by decide
    simp only [contribution, B, fixed, tri, equivariance, h1, h2, h3, h4]
  rw [h, tri_fixed]
  unfold B
  rw [walks_eq, collapse_walk]
  split
  · rename_i he
    rw [he]
  · rfl

private lemma fixed_sum (f : Cuts → R) :
    (∑ x : Cuts with rotate x = x, f x) = ∑ p : Fin 3 × Fin 2, f (fixed p) := by
  symm
  apply Finset.sum_bij (fun p _ => fixed p)
  · exact fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fixed_iff _).mpr rfl⟩
  · exact fun p _ q _ h => congrArg (fun x : Cuts => (x.2.1.1.1,x.1)) h
  · intro x hx
    exact ⟨(x.2.1.1.1,x.1), Finset.mem_univ _, (fixed_iff x).mp (Finset.mem_filter.mp hx).2⟩
  · intros; rfl

private lemma expand (T : Blocks R) (n : ℕ) :
    (walkBlock T (n * 3) (0,true) (0,true) 0).trace =
      ∑ x, contribution (symbol T ^ n) x := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, walkBlock, Matrix.of_apply, ← walks_eq, pow_mul,
    show (3 : ℕ) = 2 + 1 from rfl, pow_succ _ 2, pow_two, Matrix.mul_apply,
    Finset.sum_mul, coeff_at_sum, contribution]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]

end Orbit
open Orbit

theorem trace_cube [CharP R 3] (A C M N : Mat R) (n : ℕ) :
    let T := rule A C (cyclicTurns M N)
    (walkBlock T (n * 3) (0,true) (0,true) 0).trace =
      ((walkBlock T n (0,true) (0,true) 0).trace +
      (∑ i : Fin 2, line T n ((0,true),i) ((1,true),i) 0) +
      (∑ i : Fin 2, line T n ((0,true),i) ((2,true),i) 0)) ^ 3 := by
  dsimp only
  rw [Orbit.expand, orbit_sum rotate rotate_thrice _ (invariant_contribution A C M N n),
    fixed_sum, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [fixed_contribution, Matrix.trace, Matrix.diag_apply, walkBlock, Matrix.of_apply,
    Fin.sum_univ_two, add_pow_char]
  norm_num

end
end Turns.CycleRow
