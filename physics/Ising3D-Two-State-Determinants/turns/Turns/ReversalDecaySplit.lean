import Turns.ReversalDecayProjection
import Turns.ReversalProjection

/-!
# A concrete splitting of rational functions

The two multiplicative sets describe the group of chosen poles and the
complementary denominator factors. Poles in the same group need not be
separated. The complementary factors can include X itself.
-/

noncomputable section
namespace Turns.Decay
open scoped PowerSeries Polynomial
open Polynomial

structure PoleGroup (R : Type*) [CommRing R] where
  pole : Submonoid R[X]
  away : Submonoid R[X]
  lead : ∀ A ∈ pole, IsUnit A.leadingCoeff
  base : ∀ A ∈ pole, IsUnit (A.coeff 0)
  coprime : ∀ A ∈ pole, ∀ B ∈ away, IsCoprime A B

variable {R : Type*} [CommRing R]

theorem Regular.neg {B : R[X]} {f : R⟦X⟧} (h : Regular B f) : Regular B (-f) := by
  simpa using (Regular.zero B).sub h

namespace PoleGroup
variable (G : PoleGroup R) [Nontrivial R]

omit [Nontrivial R] in
def ambient : Subring R⟦X⟧ where
  carrier := {z | ∃ A ∈ G.pole, ∃ B ∈ G.away, Regular (A*B) z}
  zero_mem' := ⟨1,G.pole.one_mem,1,G.away.one_mem,Regular.zero _⟩
  one_mem' := ⟨1,G.pole.one_mem,1,G.away.one_mem,by simpa using
    (Regular.polynomial (A := (1 : R[X])) 1)⟩
  add_mem' := by
    rintro z u ⟨A,hA,B,hB,h⟩ ⟨C,hC,D,hD,hu⟩
    refine ⟨A*C,G.pole.mul_mem hA hC,B*D,G.away.mul_mem hB hD,?_⟩
    rw [mul_mul_mul_comm]; exact h.add hu
  neg_mem' := by
    rintro z ⟨A,hA,B,hB,h⟩
    exact ⟨A,hA,B,hB,h.neg⟩
  mul_mem' := by
    rintro z u ⟨A,hA,B,hB,h⟩ ⟨C,hC,D,hD,hu⟩
    refine ⟨A*C,G.pole.mul_mem hA hC,B*D,G.away.mul_mem hB hD,?_⟩
    rw [mul_mul_mul_comm]; exact h.mul hu

def split : Projection.Split R⟦X⟧ where
  ambient := G.ambient
  left := {
    carrier := {f | ∃ A ∈ G.pole, Proper A f}
    zero_mem' := ⟨1,G.pole.one_mem,Proper.zero (by simp)⟩
    add_mem' := by
      rintro f g ⟨A,hA,h⟩ ⟨B,hB,h'⟩
      exact ⟨A*B,G.pole.mul_mem hA hB,h.add h' (G.lead A hA) (G.lead B hB)⟩
    neg_mem' := by
      rintro f ⟨A,hA,h⟩
      exact ⟨A,hA,h.neg⟩
  }
  right := {
    carrier := {f | ∃ B ∈ G.away, Regular B f}
    zero_mem' := ⟨1,G.away.one_mem,Regular.zero _⟩
    add_mem' := by
      rintro f g ⟨A,hA,h⟩ ⟨B,hB,h'⟩
      exact ⟨A*B,G.away.mul_mem hA hB,h.add h'⟩
    neg_mem' := by
      rintro f ⟨A,hA,h⟩
      exact ⟨A,hA,h.neg⟩
  }
  lmem := by
    rintro f ⟨A,hA,h⟩
    exact ⟨A,hA,1,G.away.one_mem,by rw [mul_one]; exact h.regular⟩
  rmem := by
    rintro f ⟨B,hB,h⟩
    exact ⟨1,G.pole.one_mem,B,hB,by rwa [one_mul]⟩
  lmul := by
    rintro f g ⟨A,hA,h⟩ ⟨B,hB,h'⟩
    exact ⟨A*B,G.pole.mul_mem hA hB,h.mul h' (G.lead A hA) (G.lead B hB)⟩
  rmul := by
    rintro f g ⟨A,hA,h⟩ ⟨B,hB,h'⟩
    exact ⟨A*B,G.away.mul_mem hA hB,h.mul h'⟩
  disjoint := by
    rintro f ⟨A,hA,h⟩ ⟨B,hB,h'⟩
    exact h.zero_of_regular h' (G.coprime A hA B hB) (G.lead A hA) (G.base A hA)
  exists_part := by
    rintro z ⟨A,hA,B,hB,h⟩
    obtain ⟨f,g,rfl,hf,hg⟩ := exists_split h (G.coprime A hA B hB) (G.lead A hA) (G.base A hA)
    exact ⟨f,⟨A,hA,hf⟩,B,hB,by rwa [add_sub_cancel_left]⟩

theorem left_iff {f : R⟦X⟧} : f ∈ G.split.left ↔ ∃ A ∈ G.pole, Proper A f := Iff.rfl

theorem right_iff {f : R⟦X⟧} : f ∈ G.split.right ↔ ∃ B ∈ G.away, Regular B f := Iff.rfl

theorem ambient_iff {f : R⟦X⟧} :
    f ∈ G.split.ambient ↔ ∃ A ∈ G.pole, ∃ B ∈ G.away, Regular (A*B) f := Iff.rfl

end PoleGroup
end Turns.Decay
