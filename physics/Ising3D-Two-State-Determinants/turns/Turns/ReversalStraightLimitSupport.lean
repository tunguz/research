import Turns.ReversalStraightLimitDlog

/-! # Factorization of the phase average on independent axes -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

/-- Every displacement has zero component in direction i. -/
def Avoid (i : Fin 3) (p : Laurent A) : Prop :=
  ∀ d, p.coeff d ≠ 0 → d i = 0

def OnAxis (i : Fin 3) (p : Laurent A) : Prop :=
  ∀ j, i ≠ j → Avoid j p

variable {p q : Laurent A} {i : Fin 3}

theorem Avoid.mul (hp : Avoid i p) (hq : Avoid i q) : Avoid i (p*q) := by
  intro d hd
  by_contra h
  apply hd
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun y hy => ite_eq_right ?_
  rintro rfl
  exact h (by rw [Pi.add_apply,hp x (Finsupp.mem_support_iff.mp hx),
    hq y (Finsupp.mem_support_iff.mp hy),add_zero])

theorem Avoid.single {d : Site} {r : A} (h : d i = 0) :
    Avoid i (AddMonoidAlgebra.single d r) := by
  intro x hx
  by_cases he : x = d
  · exact he.symm ▸ h
  exact (hx (by rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne he])).elim

theorem Avoid.sum {I : Type*} {s : Finset I} {f : I → Laurent A}
    (h : ∀ x ∈ s, Avoid i (f x)) : Avoid i (∑ x ∈ s, f x) := by
  intro d hd
  by_contra e
  apply hd
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun x hx => by_contra fun hne => e (h x hx d hne)

theorem Avoid.add (hp : Avoid i p) (hq : Avoid i q) : Avoid i (p+q) := by
  intro d hd
  by_contra e
  have ep : p.coeff d = 0 := by_contra fun h => e (hp d h)
  have eq : q.coeff d = 0 := by_contra fun h => e (hq d h)
  exact hd (by simp [ep,eq])

theorem Avoid.pow (hp : Avoid i p) (m : ℕ) : Avoid i (p^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact Avoid.single (d := 0) (r := 1) rfl
  | succ m ih => rw [pow_succ]; exact ih.mul hp

theorem Avoid.scalar (r : A) : Avoid i (AddMonoidAlgebra.singleZeroRingHom r : Laurent A) :=
  Avoid.single (d := 0) (r := r) rfl

theorem Avoid.nat (n : ℕ) : Avoid i (n : Laurent A) := by
  rw [← map_natCast (AddMonoidAlgebra.singleZeroRingHom (R := A) (M := Site))]
  exact Avoid.scalar _

theorem split_origin (hp : OnAxis i p) (hq : Avoid i q) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  rw [Finset.sum_eq_single 0]
  · simp only [zero_add,Finsupp.sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · exact fun y _ hy => ite_eq_right hy
    · intro hy
      simp [Finsupp.notMem_support_iff.mp hy]
  · intro x hx hx0
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun y hy => ite_eq_right ?_
    intro he
    apply hx0
    funext j
    by_cases hij : i = j
    · subst j
      have hh := congrFun he i
      rwa [Pi.add_apply,hq y (Finsupp.mem_support_iff.mp hy),add_zero] at hh
    exact hp j hij x (Finsupp.mem_support_iff.mp hx)
  · intro hx
    simp [Finsupp.notMem_support_iff.mp hx]

def projected (P : Series A) : A⟦X⟧ := mk fun n => origin n P

theorem projected_mul {P Q : Series A}
    (hp : ∀ n, OnAxis i (coeff n P)) (hq : ∀ n, Avoid i (coeff n Q)) :
    projected (P*Q) = projected P * projected Q := by
  ext n
  rw [projected,coeff_mk,origin_def,coeff_mul,AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply',coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [projected,projected,coeff_mk,coeff_mk,origin_def,origin_def]
  exact split_origin (hp _) (hq _)

theorem Avoid.series_mul {P Q : Series A}
    (hp : ∀ n, Avoid i (coeff n P)) (hq : ∀ n, Avoid i (coeff n Q)) (k : ℕ) :
    Avoid i (coeff k (P*Q)) := by
  rw [coeff_mul]
  exact Avoid.sum fun _ _ => (hp _).mul (hq _)

end Turns.Reversal.Straight.Boundary
