import Turns.ReversalStraightWeights

/-!
# Marked Laurent support for the second straight chart

The marking is arbitrary until after all products have been taken.
An element of the monoid algebra records the parameter monomial, the
explicit power of τ and the three Laurent exponents of L. The coefficient
ring may itself contain Laurent powers of x or active phase variables.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open Finset

abbrev Deg := Exp × ℕ × (Fin 3 → ℤ)
abbrev Rep (K : Type*) [CommRing K] := AddMonoidAlgebra K Deg

def marked (z : Fin 3 → ℤ) := univ.filter fun i => z i < 0
def negSum (z : Fin 3 → ℤ) := ∑ i ∈ marked z, (-z i).toNat

def cost (m : Finset (Fin 3)) (d : Deg) : ℤ :=
  (weight d.1 : ℤ) + d.2.1 + 2*∑ i ∈ m, d.2.2 i

variable {K : Type*} [CommRing K]
variable {m : Finset (Fin 3)} {a b c : ℤ} {f g : Rep K}

def Bound (m : Finset (Fin 3)) (c : ℤ) (f : Rep K) :=
  ∀ d : Deg, f.coeff d ≠ 0 → c ≤ cost m d

/-- At equality for one marked axis there can be no explicit τ, and
in the specialization D=e=ρ=0 there can be no positive parameter weight. -/
structure Good (m : Finset (Fin 3)) (c : ℤ) (f : Rep K) : Prop where
  bound : Bound m c f
  lead : ∀ d : Deg, f.coeff d ≠ 0 → m.card = 1 → cost m d = c →
    d.2.1 = 0 ∧ (bare d.1 → weight d.1 = 0)

theorem wt_add (d e : Exp) : weight (d+e) = weight d + weight e := by
  simp only [weight,Pi.add_apply,mul_add,sum_add_distrib]

theorem cost_add (m : Finset (Fin 3)) (d e : Deg) :
    cost m (d+e) = cost m d + cost m e := by
  simp only [cost,Prod.fst_add,Prod.snd_add,Pi.add_apply,wt_add,Nat.cast_add,sum_add_distrib]
  ring

theorem bare_add (d e : Exp) : bare (d+e) ↔ bare d ∧ bare e := by
  simp only [bare,Pi.add_apply]
  omega

theorem mul_split {d : Deg} (hd : (f*g).coeff d ≠ 0) :
    ∃ i j, f.coeff i ≠ 0 ∧ g.coeff j ≠ 0 ∧ i+j = d := by
  by_contra h
  apply hd
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  exact ite_eq_right fun he => h ⟨i,j,Finsupp.mem_support_iff.mp hi,Finsupp.mem_support_iff.mp hj,he⟩

theorem add_split {d : Deg} (hd : (f+g).coeff d ≠ 0) :
    f.coeff d ≠ 0 ∨ g.coeff d ≠ 0 := by
  by_contra! h
  exact hd (by simp [h.1,h.2])

theorem Bound.weaken (hf : Bound m a f) (h : b ≤ a) : Bound m b f :=
  fun d hd => h.trans (hf d hd)

theorem Bound.good (hf : Bound m a f) (h : c < a) : Good m c f :=
  ⟨hf.weaken h.le,fun d hd _ he => False.elim ((hf d hd).not_gt (he.symm ▸ h))⟩

theorem Bound.add (hf : Bound m a f) (hg : Bound m a g) : Bound m a (f+g) :=
  fun d hd => (add_split hd).elim (hf d) (hg d)

theorem Bound.neg (hf : Bound m a f) : Bound m a (-f) := fun d hd => hf d (by simpa using hd)
theorem Bound.sub (hf : Bound m a f) (hg : Bound m a g) : Bound m a (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Bound.mul (hf : Bound m a f) (hg : Bound m b g) (h : c ≤ a+b) :
    Bound m c (f*g) := by
  intro d hd
  obtain ⟨i,j,hi,hj,rfl⟩ := mul_split hd
  rw [cost_add]
  exact h.trans (add_le_add (hf i hi) (hg j hj))

theorem Good.weaken (hf : Good m a f) (h : b ≤ a) : Good m b f := by
  rcases h.eq_or_lt with rfl | hl
  · exact hf
  · exact hf.bound.good hl

theorem Good.add (hf : Good m a f) (hg : Good m a g) : Good m a (f+g) :=
  ⟨hf.bound.add hg.bound, fun d hd => (add_split hd).elim (hf.lead d) (hg.lead d)⟩

theorem Good.neg (hf : Good m a f) : Good m a (-f) :=
  ⟨hf.bound.neg, fun d hd => hf.lead d (by simpa using hd)⟩

theorem Good.sub (hf : Good m a f) (hg : Good m a g) : Good m a (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Good.mul (hf : Good m a f) (hg : Good m b g) (h : c ≤ a+b) :
    Good m c (f*g) := by
  refine ⟨hf.bound.mul hg.bound h,?_⟩
  intro d hd hm he
  obtain ⟨i,j,hi,hj,rfl⟩ := mul_split hd
  rw [cost_add] at he
  have h₁ := hf.bound i hi
  have h₂ := hg.bound j hj
  obtain ⟨ht,hb⟩ := hf.lead i hi hm (by omega)
  obtain ⟨hu,hv⟩ := hg.lead j hj hm (by omega)
  simp only [Prod.fst_add,Prod.snd_add,wt_add,bare_add,ht,hu,add_zero]
  exact ⟨trivial,fun h => by rw [hb h.1,hv h.2,add_zero]⟩

theorem Good.zero : Good m a (0 : Rep K) := by
  constructor <;> simp [Bound]

theorem Good.single (d : Deg) (x : K) (h : a ≤ cost m d)
    (he : m.card = 1 → cost m d = a → d.2.1 = 0 ∧ (bare d.1 → weight d.1 = 0)) :
    Good m a (AddMonoidAlgebra.single d x) := by
  have aux (e : Deg) (hh : (AddMonoidAlgebra.single d x).coeff e ≠ 0) : e = d := by
    rw [AddMonoidAlgebra.coeff_single] at hh
    exact mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hh))
  exact ⟨fun e hh => (aux e hh).symm ▸ h,fun e hh => (aux e hh).symm ▸ he⟩

theorem Good.const (x : K) : Good m 0 (AddMonoidAlgebra.single 0 x) := by
  apply Good.single <;> simp [cost,weight]

theorem Good.one : Good m 0 (1 : Rep K) := Good.const 1

theorem Good.two : Good m 0 (2 : Rep K) := by
  rw [← one_add_one_eq_two]; exact Good.one.add Good.one

theorem Good.prod (hf : Good m 0 f) (hg : Good m 0 g) : Good m 0 (f*g) :=
  hf.mul hg le_rfl

theorem Good.pow (hf : Good m 0 f) (k : ℕ) : Good m 0 (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Good.one
  | succ k ih => rw [pow_succ]; exact ih.prod hf

theorem Good.sum {ι : Type*} (s : Finset ι) {p : ι → Rep K}
    (h : ∀ i ∈ s, Good m a (p i)) : Good m a (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Good.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))


/-- A normal form of the bookkeeping predicate `Product`. If there
are two marked axes, surplus weight can be placed in regular factors. -/
private theorem two {P : Prop} (n w a : ℕ) (h : 2*n ≤ w+a) : Product 2 P w a n := by
  induction n generalizing w a with
  | zero =>
    simpa only [add_zero] using Product.cons (Factor.regular (r:=2) (bare:=P) w a) Product.nil
  | succ n ih =>
    obtain ⟨u,v,hv,hw,ha⟩ : ∃ u v, MarkedU u v ∧ u ≤ w ∧ v ≤ a ∧ u+v = 2 := by
      by_cases h₁ : 2 ≤ w
      · exact ⟨2,0,.offset le_rfl,h₁,by omega⟩
      by_cases h₂ : w = 1
      · exact ⟨1,1,.bTau le_rfl le_rfl,by omega,by omega⟩
      exact ⟨0,2,.kTau le_rfl,by omega,by omega⟩
    have ht := Product.cons (Factor.unpaired (z:=0) (b:=0) hv (.inr le_rfl))
      (ih (w-u) (a-v) (by omega))
    simpa only [add_zero,Nat.add_sub_of_le hw,Nat.add_sub_of_le ha.1,add_comm 1 n] using ht

private theorem one {P : Prop} (h : ¬P) (n : ℕ) : Product 1 P (2*n) 0 n := by
  induction n with
  | zero => exact Product.nil
  | succ n ih =>
    have ht := Product.cons (Factor.shift (a:=0) h (le_refl 2)) ih
    simpa only [zero_add,Nat.mul_succ,add_comm] using ht

/-- The negative projections use the signs of the final exponents,
independently of the order in which the factors were multiplied. -/
theorem sum_marked (z : Fin 3 → ℤ) : (∑ i ∈ marked z, z i) = -(negSum z : ℤ) := by
  rw [negSum,Nat.cast_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_filter.mp hi).2
  omega

theorem hits {d : Exp} {a k : ℕ} {z : Fin 3 → ℤ}
    (h : ∀ m : Finset (Fin 3), Good m 0 f) (hp : 0 < k)
    (hc : f.coeff (d,a,z) ≠ 0) (hu : k+a+(marked z).card ≤ 2*negSum z) :
    Supported d k := by
  have hm : (marked z).card ≠ 0 := by
    intro he
    have hz : negSum z = 0 := by simp [negSum,card_eq_zero.mp he]
    omega
  have hw := (h (marked z)).bound _ hc
  simp only [cost,sum_marked] at hw
  by_cases hi : k+2 ≤ weight d
  · exact ⟨2,k%2,(k+3)/2,(k+3)/2,by decide,le_rfl,two _ _ _ (by omega),by omega⟩
  have h1 : (marked z).card = 1 := by omega
  obtain ⟨ht,hb⟩ := (h (marked z)).lead _ hc h1 (by simp only [cost,sum_marked]; omega)
  change a = 0 at ht
  change bare d → weight d = 0 at hb
  have hs := one (show ¬bare d from fun hd => by have := hb hd; omega) (negSum z)
  rw [show 2*negSum z = weight d by omega] at hs
  exact ⟨1,0,negSum z,negSum z,by decide,le_rfl,hs,by omega⟩

end Turns.Reversal.Straight.Mark

