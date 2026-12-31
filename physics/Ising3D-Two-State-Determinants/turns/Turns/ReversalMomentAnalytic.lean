import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Restricted series with coefficients in the two inactive phases

The coefficient norm used below is the supremum of the scalar absolute
values. A series is restricted when the inactive phase coefficients tend
to zero uniformly as the marker degree grows. Multiplication is controlled
by the ultrametric inequality without introducing factors counting terms.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic

open PowerSeries IsUltrametricDist Filter
open Finset (range antidiagonal)

abbrev Inact (K : Type) [CommRing K] := AddMonoidAlgebra K (ℤ × ℤ)

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {f g : (Inact K)⟦X⟧} {a b : ℝ}

def Bounded (f : (Inact K)⟦X⟧) (a : ℝ) : Prop :=
  ∀ n i, ‖(coeff n f).coeff i‖ ≤ a

def Decays (f : (Inact K)⟦X⟧) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i, ‖(coeff n f).coeff i‖ < ε

theorem sum_le {ι : Type*} {s : Finset ι} {u : ι → K} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, ‖u i‖ ≤ a) : ‖∑ i ∈ s, u i‖ ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))))

theorem sum_lt {ι : Type*} {s : Finset ι} {u : ι → K} (ha : 0 < a)
    (h : ∀ i ∈ s, ‖u i‖ < a) : ‖∑ i ∈ s, u i‖ < a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))))

omit [IsUltrametricDist K] in
theorem coeff_sum {ι : Type*} (s : Finset ι) (u : ι → Inact K) (i : ℤ × ℤ) :
    (∑ j ∈ s, u j).coeff i = ∑ j ∈ s, (u j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,ih]

theorem coeff_mul_le (P Q : Inact K) (i : ℤ × ℤ) (ha : 0 ≤ a)
    (h : ∀ j k, ‖P.coeff j * Q.coeff k‖ ≤ a) :
    ‖(P * Q).coeff i‖ ≤ a := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply sum_le ha
  intro j _
  apply sum_le ha
  intro k _
  dsimp only
  split
  · exact h j k
  · rwa [norm_zero]

theorem coeff_mul_lt (P Q : Inact K) (i : ℤ × ℤ) (ha : 0 < a)
    (h : ∀ j k, ‖P.coeff j * Q.coeff k‖ < a) :
    ‖(P * Q).coeff i‖ < a := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply sum_lt ha
  intro j _
  apply sum_lt ha
  intro k _
  dsimp only
  split
  · exact h j k
  · rwa [norm_zero]

section Basic
omit [IsUltrametricDist K]

theorem Bounded.nonneg (h : Bounded f a) : 0 ≤ a := (norm_nonneg _).trans (h 0 0)

theorem Bounded.mono (h : Bounded f a) (hab : a ≤ b) : Bounded f b :=
  fun n i => (h n i).trans hab

theorem Bounded.neg (h : Bounded f a) : Bounded (-f) a := by
  intro n i
  simpa using h n i

theorem bounded_C (x : Inact K) (h : ∀ i, ‖x.coeff i‖ ≤ a) : Bounded (C x) a := by
  intro n i
  rw [coeff_C]
  split
  · exact h i
  · simpa using (norm_nonneg _).trans (h i)

theorem phase_one (i : ℤ × ℤ) : ‖(1 : Inact K).coeff i‖ ≤ 1 := by
  change ‖(AddMonoidAlgebra.single 0 (1:K) : Inact K).coeff i‖ ≤ 1
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split <;> simp

theorem bounded_one : Bounded (1 : (Inact K)⟦X⟧) 1 := by
  simpa using bounded_C (1 : Inact K) phase_one

theorem bounded_zero : Bounded (0 : (Inact K)⟦X⟧) 0 := by
  intro n i
  simp

theorem bounded_X : Bounded (X : (Inact K)⟦X⟧) 1 := by
  intro n i
  rw [coeff_X]
  split
  · exact phase_one i
  · simp

end Basic

theorem Bounded.add (hf : Bounded f a) (hg : Bounded g b) : Bounded (f+g) (max a b) := by
  intro n i
  rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (norm_add_le_max _ _).trans (max_le_max (hf n i) (hg n i))

theorem Bounded.add' (hf : Bounded f a) (hg : Bounded g a) : Bounded (f+g) a := by
  simpa using hf.add hg

theorem Bounded.sub (hf : Bounded f a) (hg : Bounded g b) : Bounded (f-g) (max a b) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Bounded.sub' (hf : Bounded f a) (hg : Bounded g a) : Bounded (f-g) a := by
  simpa using hf.sub hg

theorem Bounded.mul (hf : Bounded f a) (hg : Bounded g b) : Bounded (f*g) (a*b) := by
  intro n i
  rw [coeff_mul,coeff_sum]
  have h := mul_nonneg hf.nonneg hg.nonneg
  apply sum_le h
  intro j _
  apply coeff_mul_le _ _ _ h
  intro k l
  rw [norm_mul]
  exact mul_le_mul (hf _ k) (hg _ l) (norm_nonneg _) hf.nonneg

theorem Bounded.pow (hf : Bounded f a) (n : ℕ) : Bounded (f^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact bounded_one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

section Decay
omit [IsUltrametricDist K]

theorem decays_C (x : Inact K) : Decays (C x) := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0] with n hn i
  simp [coeff_C, hn.ne', hε]

theorem decays_X : Decays (X : (Inact K)⟦X⟧) := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 1] with n hn i
  simp [coeff_X, hn.ne', hε]

theorem decays_one : Decays (1 : (Inact K)⟦X⟧) := by simpa using decays_C (1 : Inact K)
theorem decays_zero : Decays (0 : (Inact K)⟦X⟧) := by simpa using decays_C (0 : Inact K)

theorem Decays.neg (hf : Decays f) : Decays (-f) := by
  intro ε hε
  filter_upwards [hf ε hε] with n hn i
  simpa using hn i

theorem Decays.bdd (hf : Decays f) : ∃ a : ℝ, 0 < a ∧ Bounded f a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf 1 zero_lt_one)
  let s := (range N).biUnion fun n => (coeff n f).coeff.support
  let C := ∑ n ∈ range N, ∑ i ∈ s, ‖(coeff n f).coeff i‖
  have hn : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1+C,add_pos_of_pos_of_nonneg zero_lt_one hn,?_⟩
  intro n i
  rcases lt_or_ge n N with h|h
  · have hn' := Finset.mem_range.mpr h
    by_cases h' : i ∈ (coeff n f).coeff.support
    · have hi : i ∈ s := Finset.mem_biUnion.mpr ⟨n,hn',h'⟩
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      exact le_trans (Finset.single_le_sum (f:=fun j => ‖(coeff n f).coeff j‖)
        (fun _ _ => norm_nonneg _) hi) (Finset.single_le_sum
          (f:=fun m => ∑ j ∈ s, ‖(coeff m f).coeff j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hn')
    · rw [Finsupp.notMem_support_iff.mp h', norm_zero]
      exact add_nonneg zero_le_one hn
  · exact (hN n h i).le.trans (le_add_of_nonneg_right hn)

end Decay

theorem Decays.add (hf : Decays f) (hg : Decays g) : Decays (f+g) := by
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with n h₁ h₂ i
  rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (norm_add_le_max _ _).trans_lt (max_lt (h₁ i) (h₂ i))

theorem Decays.sub (hf : Decays f) (hg : Decays g) : Decays (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Decays.mul (hf : Decays f) (hg : Decays g) : Decays (f*g) := by
  obtain ⟨a,ha,hA⟩ := hf.bdd
  obtain ⟨b,hb,hB⟩ := hg.bdd
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hf (ε/b) (div_pos hε hb))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg (ε/a) (div_pos hε ha))
  filter_upwards [eventually_ge_atTop (M+N)] with n hn i
  rw [coeff_mul,coeff_sum]
  apply sum_lt hε
  intro j hj
  have := Finset.mem_antidiagonal.mp hj
  apply coeff_mul_lt _ _ _ hε
  intro k l
  rw [norm_mul]
  by_cases h : M ≤ j.1
  · exact (mul_le_mul_of_nonneg_left (hB _ l) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hb).mp (hM _ h k))
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hA _ k) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ ha).mp (hN _ (by omega : N ≤ j.2) l))

theorem Decays.pow (hf : Decays f) (n : ℕ) : Decays (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact decays_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

def D (K : Type) [NormedField K] [IsUltrametricDist K] : Subring (Inact K)⟦X⟧ where
  carrier := {f | Decays f}
  zero_mem' := decays_zero
  one_mem' := decays_one
  add_mem' hf hg := Decays.add hf hg
  neg_mem' hf := Decays.neg hf
  mul_mem' hf hg := Decays.mul hf hg

theorem decays_coe (f : D K) : Decays (f : (Inact K)⟦X⟧) := f.property

/-- The scalar series on two inactive phases. -/
def lift : K →+* D K :=
  (C.comp (algebraMap K (Inact K))).codRestrict (D K) (fun _ => decays_C _)

@[simp] theorem coe_lift (z : K) :
    (lift z : (Inact K)⟦X⟧) = C (AddMonoidAlgebra.single 0 z) := rfl

theorem bounded_lift (z : K) : Bounded (lift z : (Inact K)⟦X⟧) ‖z‖ := by
  rw [coe_lift]
  apply bounded_C
  intro i
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split <;> simp

variable [CompleteSpace K]

theorem Decays.summable (hf : Decays f) (i : ℤ × ℤ) :
    Summable (fun n => (coeff n f).coeff i) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf ε hε)
  refine ⟨range N, fun t ht => sum_lt hε (fun n hn => ?_)⟩
  have h := Finset.disjoint_left.mp ht hn
  exact hN n (le_of_not_gt fun e => h (Finset.mem_range.mpr e)) i

/-- Project onto zero phase and evaluate the convergent marker at one. -/
def L (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    D K →+ K where
  toFun f := ∑' n, (coeff n (f : (Inact K)⟦X⟧)).coeff 0
  map_zero' := by simp
  map_add' f g := by
    simp only [Subring.coe_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact ((decays_coe f).summable 0).tsum_add ((decays_coe g).summable 0)

theorem L_sum {f : D K} :
    HasSum (fun n => (coeff n (f : (Inact K)⟦X⟧)).coeff 0) (L K f) :=
  ((decays_coe f).summable 0).hasSum

theorem norm_L_le {f : D K} (h : Bounded (f : (Inact K)⟦X⟧) a) : ‖L K f‖ ≤ a := by
  apply le_of_tendsto (L_sum (f:=f)).norm
  exact Eventually.of_forall fun _ => sum_le h.nonneg fun n _ => h n 0

theorem L_lift_mul (z : K) (f : D K) : L K (lift z * f) = z * L K f := by
  apply HasSum.unique (L_sum (f:=lift z * f))
  have h := (L_sum (f:=f)).mul_left z
  simp only [Subring.coe_mul, coe_lift, coeff_C_mul, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero,zero_add]
  exact h

end Turns.ReversalMoment.Analytic
