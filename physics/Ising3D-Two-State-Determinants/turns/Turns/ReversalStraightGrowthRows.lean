import Turns.ReversalStraightGrowthDetFace
import Turns.ReversalProjectionMomentsEuler

/-!
# Projecting the finite determinant logarithm at infinity

Each window uses all four active-axis counts, the signed negative moment
on active phases, and the central binomial moment on inactive waves.
All powers of Y⁻¹ are cleared *before* comparing the result to the
regular-at-zero part. The bound is independent of every truncation order.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Finset

variable {K : Type*} [CommRing K] {n : ℤ} {x : K[T;T⁻¹]}

/-- Euler derivative for Y = 1−τ. -/
def euler (x : K[T;T⁻¹]) : K[T;T⁻¹] :=
  ∑ i ∈ x.coeff.support, LaurentPolynomial.C ((i:K) * x.coeff i) *
    (LaurentPolynomial.T i - LaurentPolynomial.T (i-1))

theorem Cut.scale (h : Cut n x) (c : K) : Cut n (LaurentPolynomial.C c * x) := by
  simpa using (Cut.const c).mul h

theorem Cut.euler (h : Cut n x) : Cut n (Jet.euler x) := by
  refine Cut.sum _ _ fun i hi => ?_
  have hi' : i ≤ n := le_of_not_gt (fun hf => Finsupp.mem_support_iff.mp hi (h i hf))
  exact (((Cut.term i).mono hi').sub ((Cut.term (i-1)).mono (by omega))).scale _

/-- Extra powers of ρ requested from the three axes. For a passive
axis r can only occur as the half-degree of W. -/
abbrev Extra := Fin 3 → ℕ

def window (d : Exp) := Iic (fun _ : Fin 3 => d 5)

def waveCount (m : ℕ) (r : Extra) := ∑ j : Fin 3, if j.val < m then 0 else r j
def activeCount (m : ℕ) (r : Extra) := ∑ j : Fin 3, if j.val < m then r j else 0

theorem count (m : ℕ) (r : Extra) :
    waveCount m r + activeCount m r = ∑ j, r j := by
  rw [waveCount,activeCount,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

def index (u : Index) (r : Extra) : Exp :=
  ![u 0,u 1,u 2,u 3,u 4,u 5 + ∑ j, r j]

def phaseWeight (m : ℕ) (u : Index) (r : Extra) (j : Fin 3) : ℤ :=
  if j.val < m then
    ProjectionMoments.Pole.weight m j ((u (vi j):ℤ) - u (zi j)) (r j)
  else if u (wi j) = 2*r j then (Nat.choose (2*r j) (r j) : ℤ) else 0

def projTerm (k m : ℕ) (d : Exp) (f : Ring K) (u : Index) (r : Extra) : K[T;T⁻¹] :=
  if index u r = d then
    LaurentPolynomial.C ((∏ j, phaseWeight m u r j : ℤ) : K) *
      (f.coeff u * Y K ^ (k + waveCount m r - (u 6 + activeCount m r)))
  else 0

def projected (k m : ℕ) (d : Exp) (f : Ring K) : K[T;T⁻¹] :=
  ∑ u ∈ f.coeff.support, ∑ r ∈ window d, projTerm k m d f u r

def needed (d : Exp) (f : Ring K) := d 5 + f.coeff.support.sup (fun u => u 6)

theorem Cut.projected {k : ℕ} (m : ℕ) (d : Exp) {f : Ring K} (h : Good f)
    (hk : needed d f ≤ k) : Cut ((main d:ℤ)+k) (Jet.projected k m d f) := by
  refine Cut.sum _ _ fun u hu => Cut.sum _ _ fun r _ => ?_
  rw [projTerm]
  split
  · rename_i hr
    subst d
    apply Cut.scale
    refine ((h u).mul (Cut.yp _)).mono ?_
    have h₀ := le_sup (f:=fun u : Index => u 6) hu
    have h₁ := count m r
    rw [needed] at hk
    change u 5 + (∑ j, r j) + _ ≤ k at hk
    have hk' : u 5 + (∑ j, r j) + u 6 ≤ k := (Nat.add_le_add_left h₀ _).trans hk
    change _ ≤ ((u 0 + u 1 + u 2 + (u 5 + ∑ j, r j) : ℕ) : ℤ) + k
    rw [wd]
    omega
  · exact Cut.zero

section Field
variable [Algebra ℚ K]

/-- The N-term logarithm, expanding both kinds of local inverse to N
terms as well. -/
def logarithm (K : Type*) [CommRing K] [Algebra ℚ K] (m N : ℕ) : Ring K :=
  ∑ j ∈ range N, MvPolynomial.C (LaurentPolynomial.C (algebraMap ℚ K (-1 / (j+1:ℚ)))) *
    (1 - adjusted K m N)^(j+1)

theorem Good.logarithm (m N : ℕ) : Good (Jet.logarithm K m N) :=
  Good.sum _ _ fun _ _ =>
    (Good.c (Cut.const _)).mul ((Good.one.sub (Good.adjusted m N)).pow _)

def depth (K : Type*) [CommRing K] [Algebra ℚ K] (d : Exp) (N : ℕ) :=
  (range 4).sup fun m => needed d (logarithm K m N)

def numerator (K : Type*) [CommRing K] [Algebra ℚ K] (d : Exp) (N : ℕ) :=
  ∑ m ∈ range 4, LaurentPolynomial.C ((Nat.choose 3 m * 2^m : ℕ):K) *
    projected (depth K d N) m d (logarithm K m N)

def divided (K : Type*) [CommRing K] [Algebra ℚ K] (d : Exp) (N : ℕ) :=
  let a := numerator K d N
  LaurentPolynomial.C (algebraMap ℚ K (1/6)) *
    (euler a - LaurentPolynomial.C (depth K d N : K) * a)

theorem Cut.numerator (d : Exp) (N : ℕ) :
    Cut ((main d:ℤ)+depth K d N) (Jet.numerator K d N) := by
  refine Cut.sum _ _ fun m hm => Cut.scale ?_ _
  exact Cut.projected m d (Good.logarithm _ _) (le_sup (f:=fun m => needed d (logarithm K m N)) hm)

theorem Cut.divided (d : Exp) (N : ℕ) :
    Cut ((main d:ℤ)+depth K d N) (Jet.divided K d N) :=
  ((Cut.numerator d N).euler.sub ((Cut.numerator d N).scale _)).scale _

end Field

/-- A regular-at-zero Laurent numerator represents the indicated finite
window if, after clearing Y-denominators, they differ only by the removed
negative powers of Y. This hypothesis does not include any degree bound. -/
def Represents [Algebra ℚ K] (d : Exp) (N : ℕ) (a : K[T;T⁻¹]) : Prop :=
  ∃ b : ℕ → K, a * Y K ^ depth K d N =
    divided K d N - ∑ i ∈ range (depth K d N), LaurentPolynomial.C (b i) * Y K ^ i

def Windows [Algebra ℚ K] (f : Exp → K[T;T⁻¹]) : Prop :=
  ∀ d, ∃ N : ℕ, Represents d N (f d)

theorem Represents.cut [Algebra ℚ K] {d : Exp} {N : ℕ} (h : Represents d N x) :
    Cut (main d) x := by
  obtain ⟨b,hb⟩ := h
  apply Cut.cancel_pow (depth K d N)
  rw [hb]
  refine (Cut.divided d N).sub (Cut.sum _ _ fun i hi => ?_)
  have := mem_range.mp hi
  exact ((Cut.yp i).mono (by omega)).scale _

theorem Windows.growth {K : Type*} [NormedField K] [CharZero K]
    {f : Exp → K[T;T⁻¹]} (h : Windows f) : Growth f := by
  intro d
  obtain ⟨N,hN⟩ := h d
  exact hN.cut.trunc

end Turns.Reversal.Straight.Infinity.Jet
