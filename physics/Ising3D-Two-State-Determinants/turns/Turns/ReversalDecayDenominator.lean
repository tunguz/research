import Turns.ReversalProjectionMomentsDenominator
import Turns.ReversalProjectionDivide
import Turns.ReversalDecayLaurent

/-!
# Sector denominators after changes of scale

A finite regrouping may involve different denominator powers and different
Laurent shifts in each summand. Removing the negative powers introduces
no new poles, including over rings with zero divisors.
-/
noncomputable section
namespace Turns
open scoped PowerSeries Polynomial
open Polynomial Decay Decay.PoleGroup

variable {R S ι : Type*} [CommRing R] [CommRing S]

namespace Decay

def Localized (A : R[X]) (f : R⟦X⟧) := ∃ d : ℕ, Regular (A^d) f

namespace Localized
variable {A : R[X]} {f g : R⟦X⟧}

theorem polynomial (p : R[X]) : Localized A (↑p : R⟦X⟧) := ⟨0,Regular.polynomial p⟩

theorem add (hf : Localized A f) (hg : Localized A g) : Localized A (f+g) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,by rw [pow_add]; exact hd.add he⟩

theorem mul (hf : Localized A f) (hg : Localized A g) : Localized A (f*g) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  exact ⟨d+e,by rw [pow_add]; exact hd.mul he⟩

theorem neg (hf : Localized A f) : Localized A (-f) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,hd.neg⟩

theorem euler (hf : Localized A f) : Localized A (PowerSeries.X * d⁄dX f) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d+d,by rw [pow_add]; exact hd.euler⟩

theorem sum {s : Finset ι} {u : ι → R⟦X⟧} (hu : ∀ i ∈ s, Localized A (u i)) :
    Localized A (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨0,Regular.zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu _ (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      hu j (Finset.mem_insert_of_mem hj))

theorem tail (hf : Localized A f) (k : ℕ) : Localized A (PoleGroup.tail k f) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨p,hp⟩ := tail_regular k hd
  rw [coe_mul,coe_pow (φ := X) k,coe_X, ← mul_assoc] at hp
  refine ⟨d,FiniteTail.polynomial ⟨p.natDegree+1,fun n hn => ?_⟩⟩
  rw [← PowerSeries.coeff_mul_X_pow _ k n,hp,coeff_coe,
    coeff_eq_zero_of_natDegree_lt (by omega)]

theorem shifted {s : Finset ι} {u : ι → R⟦X⟧}
    (hu : ∀ i ∈ s, Localized A (u i)) (m : ι → ℕ) (a : ι → R) :
    Localized A (∑ i ∈ s, PowerSeries.X ^ m i * PowerSeries.C (a i) * u i) := by
  apply sum
  intro i hi
  apply mul _ (hu i hi)
  have h :=
    (polynomial (A := A) (X ^ m i * C (a i)))
  rwa [coe_mul,coe_pow,coe_X,coe_C] at h

theorem of_map {φ : R →+* S} (hinj : Function.Injective φ)
    (hf : Localized (A.map φ) (PowerSeries.map φ f)) : Localized A f := by
  obtain ⟨d,p,hp⟩ := hf
  rw [← Polynomial.map_pow,polynomial_map_coe,← map_mul] at hp
  refine ⟨d,FiniteTail.polynomial ⟨p.natDegree+1,fun n hn => ?_⟩⟩
  apply hinj
  rw [← PowerSeries.coeff_map,hp,coeff_coe,coeff_eq_zero_of_natDegree_lt hn,map_zero]

end Localized
end Decay

namespace Reversal.ProjectionMoments.Pole

open Turns.Projection

variable {M B : R} {f : ℕ → R⟦X⟧}

theorem sector_of_localized (h : ∀ m ≤ 3, Localized (D M B m) (f m)) :
    Sector M B (f 0) (f 1) (f 2) (f 3) := by
  obtain ⟨a,ha⟩ := h 0 (by decide)
  obtain ⟨b,hb⟩ := h 1 (by decide)
  obtain ⟨c,hc⟩ := h 2 (by decide)
  obtain ⟨d,hd⟩ := h 3 (by decide)
  refine ⟨⟨0,?_⟩,⟨0,b,?_⟩,⟨0,c,c,?_⟩,⟨0,2*d,d,?_⟩⟩
  · simpa [D] using ha
  · simpa [D] using hb
  · simpa [D,mul_pow] using hc
  · simpa [D,mul_pow,pow_mul] using hd

/-- At each parameter degree a_n each moment contributes one summand.
N can be the maximal shift, with e i = N - shift i. -/
theorem sector_of_shifted {s : Finset ι} {u : ℕ → ι → R⟦X⟧}
    (hu : ∀ m ≤ 3, ∀ i ∈ s, Localized (D M B m) (u m i))
    (e : ι → ℕ) (a : ι → R) (N : ℕ) :
    let g := fun m => PoleGroup.tail N
      (∑ i ∈ s, PowerSeries.X ^ e i * PowerSeries.C (a i) * u m i)
    Sector M B (g 0) (g 1) (g 2) (g 3) := by
  exact sector_of_localized (f := fun m => PoleGroup.tail N
    (∑ i ∈ s, PowerSeries.X ^ e i * PowerSeries.C (a i) * u m i))
    fun m hm => (Localized.shifted (hu m hm) e a).tail N

theorem sector_of_euler (h : ∀ m ≤ 3, Localized (D M B m) (f m)) :
    let g := fun m => PowerSeries.X * d⁄dX (f m)
    Sector M B (g 0) (g 1) (g 2) (g 3) :=
  sector_of_localized (f := fun m => PowerSeries.X * d⁄dX (f m))
    fun m hm => (h m hm).euler

theorem D_map (φ : R →+* S) (M B : R) (m : ℕ) :
    (D M B m).map φ = D (φ M) (φ B) m := by
  unfold D
  split
  · rw [Polynomial.map_one]
  · simp only [PoleGroup.factor, Polynomial.map_add,Polynomial.map_natCast,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
      Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,_root_.map_add,_root_.map_sub,
      _root_.map_mul,map_natCast]

/-- Denominators of an integral series descend from the coefficient field. -/
theorem sector_of_map (φ : R →+* S) (hinj : Function.Injective φ)
    (h : ∀ m ≤ 3, Localized (D (φ M) (φ B) m) (PowerSeries.map φ (f m))) :
    Sector M B (f 0) (f 1) (f 2) (f 3) :=
  sector_of_localized fun m hm => Localized.of_map hinj (by rw [D_map]; exact h m hm)

end Reversal.ProjectionMoments.Pole
end Turns
