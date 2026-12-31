import Turns.ReversalMomentCone
import Mathlib.Algebra.Module.Rat

/-!
# The last pole's support cone

Keep all three indices simultaneously. Cost is the sum of the orders
of the negative powers of D. It is subadditive even in products where
positive D powers cancel negative ones.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Finset

variable {R : Type*} [CommRing R]

def cost (i : Ix) : ℕ := (-i.2.2.1).toNat + (-i.2.2.2.1).toNat + (-i.2.2.2.2).toNat

def Safe (i : Ix) : Prop := 0 ≤ i.1 ∧ 0 ≤ i.2.1 ∧ 2*(cost i:ℤ) ≤ i.1+i.2.1

instance (i : Ix) : Decidable (Safe i) := by unfold Safe; infer_instance

theorem Safe.add {i j : Ix} (hi : Safe i) (hj : Safe j) : Safe (i+j) := by
  simp only [Safe,cost,Prod.fst_add,Prod.snd_add] at *
  omega

def Good (F : Ph R) : Prop := ∀ i ∈ F.coeff.support, Safe i

theorem good_zero : Good (0 : Ph R) := by simp [Good]

theorem good_single (i : Ix) (r : R) (h : Safe i) :
    Good (AddMonoidAlgebra.single i r) := by
  intro j hj
  rw [AddMonoidAlgebra.coeff_single] at hj
  have hji : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
  rwa [hji]

theorem good_one : Good (1 : Ph R) := good_single 0 1 (by decide)

variable {F G : Ph R}

theorem Good.add (hf : Good F) (hg : Good G) : Good (F+G) := by
  intro i hi
  by_contra h
  have hF := Finsupp.notMem_support_iff.mp (fun h' => h (hf i h'))
  have hG := Finsupp.notMem_support_iff.mp (fun h' => h (hg i h'))
  exact Finsupp.mem_support_iff.mp hi (by simp [hF,hG])

theorem Good.neg (hf : Good F) : Good (-F) := by
  intro i hi
  apply hf
  simpa using hi

theorem Good.mul (hf : Good F) (hg : Good G) : Good (F*G) := by
  intro e he
  by_contra h
  apply Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  apply ite_eq_right
  rintro rfl
  exact h ((hf i hi).add (hg j hj))

theorem good_sum {ι : Type*} {s : Finset ι} {f : ι → Ph R}
    (h : ∀ i ∈ s, Good (f i)) : Good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact good_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

def ConeSeries (F : S R) : Prop := ∀ n, Good (coeff n F)

section
variable {A B : S R}

theorem cone_C {a : Ph R} (ha : Good a) : ConeSeries (C a) := by
  intro n
  rw [coeff_C]
  split
  · exact ha
  · exact good_zero

theorem cone_one : ConeSeries (1 : S R) := by simpa using cone_C (good_one (R:=R))

theorem cone_X : ConeSeries (X : S R) := by
  intro n
  rw [coeff_X]
  split
  · exact good_one
  · exact good_zero

theorem ConeSeries.add (ha : ConeSeries A) (hb : ConeSeries B) : ConeSeries (A+B) := by
  intro n
  rw [map_add]
  exact (ha n).add (hb n)

theorem ConeSeries.sub (ha : ConeSeries A) (hb : ConeSeries B) : ConeSeries (A-B) := by
  intro n
  rw [map_sub,sub_eq_add_neg]
  exact (ha n).add (hb n).neg

theorem ConeSeries.mul (ha : ConeSeries A) (hb : ConeSeries B) : ConeSeries (A*B) := by
  intro n
  rw [coeff_mul]
  exact good_sum fun i _ => (ha i.1).mul (hb i.2)

theorem ConeSeries.pow (ha : ConeSeries A) (j : ℕ) : ConeSeries (A^j) := by
  induction j with
  | zero => rw [pow_zero]; exact cone_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem ConeSeries.log [Algebra ℚ R] (ha : ConeSeries A) (h₀ : constantCoeff A = 1) :
    ConeSeries (logOf A) := by
  intro n
  have h := Axis.coeff_log_complement (1-A) (by simp [h₀]) n
  rw [sub_sub_cancel] at h
  rw [h]
  refine good_sum fun i _ => Good.mul ?_ (((cone_one.sub ha).pow i) n)
  exact good_single 0 (algebraMap ℚ R _) (by decide)
end

theorem cone_scalar (x : R) : ConeSeries (scalar x) :=
  (cone_C (good_single 0 x (by decide))).mul cone_X

theorem cone_v (i : Ix) (hi : Safe i) : ConeSeries (v i : S R) :=
  cone_C (good_single i _ hi)

theorem cone_D (i : Fin 3) : ConeSeries (D i : S R) :=
  cone_v _ (by fin_cases i <;> decide)

theorem cone_w : ConeSeries (w : S R) := cone_v _ (by decide)
theorem cone_τ : ConeSeries (τ : S R) := cone_v _ (by decide)

