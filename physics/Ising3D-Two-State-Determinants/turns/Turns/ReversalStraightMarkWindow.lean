import Turns.ReversalStraightMarkRead

/-!
# A uniform active-axis window

A term of the j-th power loses at most 3j active phase degrees. Every
change to a truncated inverse of 1−V beyond order t raises at least
one active exponent to t before that loss. Once t ≥ 3n, the projected
rows for the length-n logarithm are independent of the truncation.
The bound is uniform in x, τ and the parameter monomial.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection.Window
open Finset
open scoped LaurentPolynomial
open ProjectionMoments (Exponents)

variable {K : Type*} [CommRing K] {k t a b c : ℕ} {p q : Coeff K}

def coord (e : Exponents) (i : Fin 3) : ℤ := ![e.1,e.2.1,e.2.2] i

theorem coord_add (e f : Exponents) (i : Fin 3) :
    coord (e+f) i = coord e i + coord f i := by fin_cases i <;> rfl

theorem low_coord (h : ProjectionMoments.Bounded p a) {e : Exponents} (he : e ∈ p.coeff.support) (i : Fin 3) :
    -(a:ℤ) ≤ coord e i := by
  have hh := h e he
  unfold ProjectionMoments.cost at hh
  fin_cases i <;> simp [coord] <;> omega

def High (k t a : ℕ) (p : Coeff K) : Prop :=
  ∀ e ∈ p.coeff.support, ∃ i : Fin 3, i.val < k ∧ (t:ℤ) - a ≤ coord e i

theorem High.zero : High k t a (0 : Coeff K) := by simp [High]

theorem High.add (hp : High k t a p) (hq : High k t a q) : High k t a (p+q) := by
  intro e he
  by_contra hn
  have h₁ := Finsupp.notMem_support_iff.mp (fun h => hn (hp e h))
  have h₂ := Finsupp.notMem_support_iff.mp (fun h => hn (hq e h))
  exact Finsupp.mem_support_iff.mp he (by simp [h₁,h₂])

theorem High.neg (hp : High k t a p) : High k t a (-p) :=
  fun e he => hp e (by simpa using he)

theorem High.weaken (hp : High k t a p) (h : a ≤ b) : High k t b p := by
  intro e he
  obtain ⟨i,hi,he'⟩ := hp e he
  exact ⟨i,hi,by omega⟩

theorem High.mul (hp : High k t a p) (hq : ProjectionMoments.Bounded q b) : High k t (a+b) (p*q) := by
  intro e he
  by_contra hn
  apply Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  apply ite_eq_right
  rintro rfl
  obtain ⟨l,hl,hc⟩ := hp i hi
  have hq' := low_coord hq hj l
  exact hn ⟨l,hl,by rw [coord_add]; omega⟩

theorem High.sum {ι : Type*} (s : Finset ι) {p : ι → Coeff K}
    (h : ∀ i ∈ s, High k t a (p i)) : High k t a (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact High.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem kernel_zero (K : Type*) [CommRing K] {e : Exponents} (i : Fin 3)
    (hi : i.val < k) (he : 0 ≤ coord e i) : kernel K k e = 0 := by
  fin_cases i <;> simp [coord] at hi he
  · simp [kernel,show 1 ≤ k by omega,ProjectionMoments.xi_eq,not_lt.mpr he]
  · simp [kernel,show 2 ≤ k by omega,ProjectionMoments.xi_eq,not_lt.mpr he]
  · simp [kernel,show 3 ≤ k by omega,ProjectionMoments.xi_eq,not_lt.mpr he]

theorem High.zero_contract (hp : High k t a p) (ht : a ≤ t) (r : ℕ) :
    contract K k r p = 0 := by
  change p.coeff.sum (fun e x => multiplier K k r e * x) = _
  unfold Finsupp.sum
  refine sum_eq_zero fun e he => ?_
  obtain ⟨i,hi,hc⟩ := hp e he
  simp [multiplier,kernel_zero K i hi (by omega : 0 ≤ coord e i)]

theorem high_v (i : Fin 3) (hi : i.val < k) (j : ℕ) (hj : t ≤ j) :
    High k t 0 ((ProjectionMoments.V i)^j : Coeff K) := by
  intro e he
  rw [ProjectionMoments.V,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.coeff_single] at he
  have heq : e = j • ProjectionMoments.axis i := mem_singleton.mp
    (Finsupp.support_single_subset he)
  refine ⟨i,hi,?_⟩
  rw [heq]
  fin_cases i <;> simp [coord,ProjectionMoments.axis,hj]

theorem high_tail (i : Fin 3) (hi : i.val < k) (u : ℕ) (hu : t ≤ u) :
    High k t 0 (∑ j ∈ range u, ((ProjectionMoments.V i)^j : Coeff K) -
      ∑ j ∈ range t, ((ProjectionMoments.V i)^j : Coeff K)) := by
  rw [← Finset.sum_sdiff_eq_sub (range_mono hu)]
  apply High.sum
  intro j hj
  exact high_v i hi j (le_of_not_gt (fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h)))

variable {F G H J : Rep (Coeff K)}

def Low (a : ℕ) (F : Rep (Coeff K)) := ∀ d : Deg, ProjectionMoments.Bounded (F.coeff d) a
def Tail (k t a : ℕ) (F : Rep (Coeff K)) := ∀ d : Deg, High k t a (F.coeff d)

theorem low_zero : Low a (0 : Rep (Coeff K)) := by
  simp [Low,ProjectionMoments.Bounded]

theorem Low.add (hf : Low a F) (hg : Low a G) : Low a (F+G) :=
  fun d => (hf d).add (hg d)

theorem Low.neg (hf : Low a F) : Low a (-F) :=
  fun d e he => hf d e (by simpa using he)

theorem Low.weaken (hf : Low a F) (h : a ≤ b) : Low b F :=
  fun d => (hf d).mono h

theorem Low.mul (hf : Low a F) (hg : Low b G) : Low (a+b) (F*G) := by
  have hsum {ι : Type} (s : Finset ι) (p : ι → Coeff K)
      (h : ∀ i ∈ s, ProjectionMoments.Bounded (p i) (a+b)) : ProjectionMoments.Bounded (∑ i ∈ s, p i) (a+b) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ProjectionMoments.Bounded]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))
  intro d
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine hsum _ _ fun i _ => hsum _ _ fun j _ => ?_
  dsimp only
  split
  · exact (hf i).mul (hg j)
  · simp [ProjectionMoments.Bounded]

theorem Tail.mul (hf : Tail k t a F) (hg : Low b G) : Tail k t (a+b) (F*G) := by
  intro d
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine High.sum _ fun i _ => High.sum _ fun j _ => ?_
  dsimp only
  split
  · exact (hf i).mul (hg j)
  · exact High.zero

structure Close (k t a : ℕ) (F G : Rep (Coeff K)) : Prop where
  left : Low a F
  right : Low a G
  tail : Tail k t a (F-G)

namespace Close
theorem weaken (hf : Close k t a F G) (h : a ≤ b) : Close k t b F G :=
  ⟨hf.left.weaken h, hf.right.weaken h, fun d => (hf.tail d).weaken h⟩

theorem add (hf : Close k t a F G) (hg : Close k t a H J) : Close k t a (F+H) (G+J) := by
  refine ⟨hf.left.add hg.left,hf.right.add hg.right,?_⟩
  rw [add_sub_add_comm]
  exact fun d => (hf.tail d).add (hg.tail d)

theorem neg (hf : Close k t a F G) : Close k t a (-F) (-G) := by
  refine ⟨hf.left.neg,hf.right.neg,?_⟩
  have hd : -F - -G = -(F-G) := by abel
  rw [hd]
  exact fun d => (hf.tail d).neg

theorem sub (hf : Close k t a F G) (hg : Close k t a H J) : Close k t a (F-H) (G-J) := by
  rw [sub_eq_add_neg,sub_eq_add_neg G]
  exact hf.add hg.neg

theorem mul (hf : Close k t a F G) (hg : Close k t b H J) :
    Close k t (a+b) (F*H) (G*J) := by
  refine ⟨hf.left.mul hg.left,hf.right.mul hg.right,?_⟩
  rw [show F*H-G*J = (F-G)*H + (H-J)*G by ring]
  intro d
  have hh := (hg.tail.mul hf.right) d
  rw [add_comm b a] at hh
  exact ((hf.tail.mul hg.left) d).add hh

theorem mu (hf : Close k t a F G) (hg : Close k t b H J) (h : a+b ≤ c) :
    Close k t c (F*H) (G*J) := (hf.mul hg).weaken h

theorem zero : Close k t a (0 : Rep (Coeff K)) 0 := by
  refine ⟨low_zero,low_zero,?_⟩
  simp [Tail,High]

theorem sum {ι : Type*} (s : Finset ι) {p q : ι → Rep (Coeff K)}
    (h : ∀ i ∈ s, Close k t a (p i) (q i)) :
    Close k t a (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem single (d : Deg) (hp : ProjectionMoments.Bounded p a)
    (hq : ProjectionMoments.Bounded q a) (h : High k t a (p-q)) :
    Close k t a (AddMonoidAlgebra.single d p) (AddMonoidAlgebra.single d q) := by
  have hs {z : Coeff K} (hz : ProjectionMoments.Bounded z a) :
      Low a (AddMonoidAlgebra.single d z) := by
    intro e
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split
    · exact hz
    · simp [ProjectionMoments.Bounded]
  refine ⟨hs hp,hs hq,?_⟩
  intro e
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finsupp.single_apply]
  split
  · exact h
  · rw [sub_self]; exact High.zero

theorem eq (hf : Low a F) : Close k t a F F := by
  refine ⟨hf,hf,?_⟩
  rw [sub_self]
  exact fun _ => High.zero

theorem basic (d : Deg) : Close k t 0 (AddMonoidAlgebra.single d (1:Coeff K))
    (AddMonoidAlgebra.single d 1) :=
  single d ProjectionMoments.bounded_one ProjectionMoments.bounded_one
    (by rw [sub_self]; exact High.zero)

theorem one : Close k t 0 (1 : Rep (Coeff K)) 1 := basic 0

theorem natCast (n : ℕ) : Close k t 0 (n : Rep (Coeff K)) n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add one

theorem two : Close k t 0 (2 : Rep (Coeff K)) 2 := by
  simpa using (natCast (K:=K) (k:=k) (t:=t) 2)

theorem pow (hf : Close k t a F G) (j : ℕ) : Close k t (a*j) (F^j) (G^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero,mul_zero]; exact one
  | succ j ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul hf

theorem pow0 (hf : Close k t 0 F G) (j : ℕ) : Close k t 0 (F^j) (G^j) := by
  simpa using hf.pow j

theorem geo (hf : Close k t 0 F G) (j : ℕ) : Close k t 0 (geo j F) (geo j G) :=
  sum _ fun i _ => hf.pow0 i

theorem lift_eq (hf : Close k t a F G) (ht : a ≤ t) (r : ℕ) :
    lift K k r F = lift K k r G := by
  unfold lift
  congr 1
  ext d e
  rw [project_coeff,project_coeff]
  have hh := (hf.tail d).zero_contract ht r
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,map_sub,sub_eq_zero] at hh
  rw [hh]

end Close

theorem Low.C (hp : ProjectionMoments.Bounded p a) : Low a (Mark.C p) :=
  (Close.single (k:=0) (t:=0) 0 hp hp (by rw [sub_self]; exact High.zero)).left

theorem Low.one : Low 0 (1 : Rep (Coeff K)) := Low.C ProjectionMoments.bounded_one

theorem Low.sub (hf : Low a F) (hg : Low a G) : Low a (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Low.pow (hf : Low a F) (j : ℕ) : Low (a*j) (F^j) :=
  ((Close.eq (k:=0) (t:=0) hf).pow j).left


theorem Close.logSum {A : Type*} [Field A] {F G : Rep (Coeff A)}
    (hf : Close k t a F G) (n : ℕ) :
    Close k t (a*n) (Mark.logSum n (logWeight A) F) (Mark.logSum n (logWeight A) G) := by
  apply Close.sum
  intro j hj
  have hc : Low 0 (C (logWeight A j)) := Low.C (ProjectionMoments.cc _)
  apply (Close.eq hc).mu ((hf.sub (Close.one.weaken (Nat.zero_le _))).pow j)
  rw [zero_add]
  exact Nat.mul_le_mul_left _ (mem_range.mp hj).le

end Turns.Reversal.Straight.Mark.Projection.Window

