import Turns.ReversalStraightResonanceGrade
import Turns.ReversalStraightSubstituteTopFace

/-!
# Evaluating a marked projection without enumerating parameter monomials

The exponents of the three straight factors must be fixed on the
summand under consideration. The degree in τ is then forced by the
weight and the zero-cost constraint.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset Infinity
open scoped PowerSeries

abbrev Rays := Fin 3 → ℤ

def Admissible (s : Bool) (d : Exp) : Prop :=
  d 5 = 0 ∧ (s = true → bare d)

theorem Admissible.add {s : Bool} {d e : Exp} (hd : Admissible s d) (he : Admissible s e) :
    Admissible s (d+e) :=
  ⟨by simp [hd.1,he.1],fun h => (bare_add d e).mpr ⟨hd.2 h,he.2 h⟩⟩

theorem Admissible.zero {s : Bool} : Admissible s 0 := by simp [Admissible,bare]

section Pure
variable {K : Type*} [CommRing K] {s : Bool} {z r : Rays} {F G : Rep K}

def Pure (s : Bool) (z : Rays) (F : Rep K) : Prop :=
  ∀ t : Deg, F.coeff t ≠ 0 → t.2.2 = z ∧ Admissible s t.1

theorem Pure.add (hf : Pure s z F) (hg : Pure s z G) : Pure s z (F+G) :=
  fun t ht => (add_split ht).elim (hf t) (hg t)

theorem Pure.neg (hf : Pure s z F) : Pure s z (-F) :=
  fun t ht => hf t (by simpa using ht)

theorem Pure.mul (hf : Pure s z F) (hg : Pure s r G) : Pure s (z+r) (F*G) := by
  intro t ht
  obtain ⟨i,j,hi,hj,rfl⟩ := mul_split ht
  exact ⟨congrArg₂ (· + ·) (hf i hi).1 (hg j hj).1, (hf i hi).2.add (hg j hj).2⟩

theorem Pure.left (hf : Pure s z F) (hg : Pure s 0 G) : Pure s z (F*G) := by
  simpa only [add_zero] using hf.mul hg

theorem Pure.right (hg : Pure s z G) (hf : Pure s 0 F) : Pure s z (F*G) := by
  simpa only [zero_add] using hf.mul hg

theorem Pure.single (d : Exp) (a : ℕ) (z : Rays) (x : K) (h : Admissible s d) :
    Pure s z (AddMonoidAlgebra.single (d,a,z) x) := by
  intro t ht
  rw [AddMonoidAlgebra.coeff_single] at ht
  have he : t = (d,a,z) := mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr ht))
  subst t
  exact ⟨rfl,h⟩

theorem Pure.one : Pure s 0 (1 : Rep K) := Pure.single 0 0 0 1 Admissible.zero
theorem Pure.scalar (x : K) : Pure s 0 (C x) := Pure.single 0 0 0 x Admissible.zero
theorem Pure.time : Pure s 0 (tau : Rep K) := Pure.single 0 1 0 1 Admissible.zero
theorem Pure.prm (i : Fin 6) (h : Admissible s (Pi.single i 1)) :
    Pure s 0 (param i : Rep K) := Pure.single _ 0 0 1 h
theorem Pure.rail (i : Fin 3) :
    Pure s (Pi.single i (-1)) (axis i (-1) : Rep K) :=
  Pure.single 0 0 _ 1 Admissible.zero

theorem Pure.pow (hf : Pure s z F) (n : ℕ) : Pure s (n • z) (F^n) := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact Pure.one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul hf

theorem Pure.zeroPow (hf : Pure s 0 F) (n : ℕ) : Pure s 0 (F^n) := by
  simpa only [smul_zero] using hf.pow n

end Pure

variable {K : Type*} [NormedField K] (x : Point K)

def exponent : Multiplicative Deg →* K⟦X⟧ where
  toFun t := PowerSeries.C (mono x t.toAdd.1) * PowerSeries.X ^ weight t.toAdd.1
  map_one' := by
    change PowerSeries.C (mono x 0) * PowerSeries.X ^ weight 0 = 1
    simp [mono,weight]
  map_mul' a b := by
    have hm (d e : Exp) : mono x (d+e) = mono x d * mono x e := by
      simp [mono,pow_add,prod_mul_distrib]
    rw [show (a*b).toAdd.1 = a.toAdd.1 + b.toAdd.1 from rfl,hm,wt_add,pow_add,map_mul]
    ring

def evaluate : Rep K →+* K⟦X⟧ :=
  AddMonoidAlgebra.liftNCRingHom PowerSeries.C (exponent x) (fun _ _ => Commute.all _ _)

theorem ev_single (t : Deg) (a : K) :
    evaluate x (AddMonoidAlgebra.single t a) =
      PowerSeries.C (mono x t.1 * a) * PowerSeries.X ^ weight t.1 := by
  rw [evaluate,AddMonoidAlgebra.liftNCRingHom_single,map_mul]
  change PowerSeries.C a * (PowerSeries.C (mono x t.1) * PowerSeries.X ^ weight t.1) = _
  ring

theorem ev_C (a : K) : evaluate x (C a) = PowerSeries.C a := by
  rw [C,ev_single]; simp [weight,mono]

theorem ev_param (i : Fin 6) :
    evaluate x (param i) = PowerSeries.C (x i) * PowerSeries.X ^ wt i := by
  have hh : mono x (Pi.single i 1) = x i := by
    rw [mono,prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [param,ev_single,wt_single,hh,mul_one]

theorem ev_axis (i : Fin 3) (a : ℤ) : evaluate x (axis i a) = 1 := by
  rw [axis,ev_single]; simp [weight,mono]

theorem ev_tau : evaluate x tau = 1 := by
  rw [tau,ev_single]; simp [weight,mono]

def read (s : Bool) (w : ℕ) (m : Finset (Fin 3)) : Rep K →+ K where
  toFun F := ∑ d ∈ slice s w, mono x d * faceValue d m F
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,sum_add_distrib]

theorem read_apply (s : Bool) (w : ℕ) (m : Finset (Fin 3)) (F : Rep K) :
    read x s w m F = ∑ d ∈ slice s w, mono x d * faceValue d m F := rfl

theorem read_single (s : Bool) (w : ℕ) (m : Finset (Fin 3)) (t : Deg) (a : K)
    (ha : Admissible s t.1) (hm : marked t.2.2 = m) :
    read x s w m (AddMonoidAlgebra.single t a) =
      PowerSeries.coeff w (evaluate x (AddMonoidAlgebra.single t a)) *
        ∏ i, axisTop K (t.2.2 i) := by
  rw [read_apply,ev_single,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  simp only [faceValue_single,hm,and_true,mul_ite,mul_zero]
  rw [sum_ite_eq]
  have hs : keep s w t.1 ↔ weight t.1 = w := ⟨And.left,fun h => ⟨h,ha⟩⟩
  simp only [mem_slice,hs]
  split_ifs <;> first | (exfalso; omega) | ring

theorem read_pure {s : Bool} {z : Rays} {F : Rep K} (w : ℕ) (m : Finset (Fin 3))
    (hf : Pure s z F) (hm : marked z = m) :
    read x s w m F = PowerSeries.coeff w (evaluate x F) * ∏ i, axisTop K (z i) := by
  rw [← AddMonoidAlgebra.sum_coeff_single F,map_finsuppSum,map_finsuppSum,map_finsuppSum]
  unfold Finsupp.sum
  rw [sum_mul]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hz,ha⟩ := hf t (Finsupp.mem_support_iff.mp ht)
  dsimp only
  rw [read_single _ _ _ _ _ _ ha (by rw [hz,hm]),hz]

end Turns.Reversal.Straight.Mark.Frozen
