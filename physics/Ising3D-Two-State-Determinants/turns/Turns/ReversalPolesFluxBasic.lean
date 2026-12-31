import Turns.ReversalPolesFlux

/-! # Basic operations on the weighted Laurent filtration -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries
variable {A : Type*} [CommRing A] {f g : Graded A} {n m : ℤ}

theorem At.mono (h : At n f) (hm : m ≤ n) : At m f :=
  fun j i hi => h j i (hi.trans_le hm)

theorem At.zero (n : ℤ) : At n (0 : Graded A) := by
  intro j i _
  rw [map_zero,HahnSeries.coeff_zero]

theorem At.add (hf : At n f) (hg : At n g) : At n (f+g) := by
  intro j i hi
  rw [map_add,HahnSeries.coeff_add,hf j i hi,hg j i hi,zero_add]

theorem At.neg (hf : At n f) : At n (-f) := by
  intro j i hi
  rw [map_neg,HahnSeries.coeff_neg,hf j i hi,neg_zero]

theorem At.sub (hf : At n f) (hg : At n g) : At n (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem At.sum {ι : Type*} {s : Finset ι} {p : ι → Graded A}
    (hp : ∀ i ∈ s, At n (p i)) : At n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact At.zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

theorem At.tick (i : ℤ) (a : A) : At i (Flux.tick i a) := by
  intro j r h
  rw [Flux.tick,coeff_C]
  split
  · exact HahnSeries.coeff_single_of_ne (by omega)
  · exact HahnSeries.coeff_zero

theorem At.one : At 0 (1 : Graded A) := by
  simpa [Flux.tick] using At.tick 0 (1 : A)

theorem At.X : At 4 (PowerSeries.X : Graded A) := by
  intro j i h
  rw [coeff_X]
  split
  · rw [HahnSeries.coeff_one,ite_eq_right (by omega)]
  · exact HahnSeries.coeff_zero

theorem tick_mul (i j : ℤ) (a b : A) : tick i a * tick j b = tick (i+j) (a*b) := by
  rw [tick,tick,tick,← map_mul,HahnSeries.single_mul_single]

theorem tick_add (i : ℤ) (a b : A) : tick i a + tick i b = tick i (a+b) := by
  rw [tick,tick,tick,← map_add,HahnSeries.single_add]

@[simp] theorem tick_one : tick 0 (1 : A) = 1 := by simp [tick]

end Turns.Reversal.Straight.Flux
