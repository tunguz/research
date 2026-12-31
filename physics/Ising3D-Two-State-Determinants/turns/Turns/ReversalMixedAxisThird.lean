import Turns.ReversalMixedCubic
import Turns.ReversalDecayEuler
import Turns.ReversalDecayFactors
import Mathlib.Tactic.ComputeDegree

/-!
# The cubic term with three active axes

Keep the ratio t=q/p arbitrary over the original ring. The two linear
factors merge only after reduction, so the Euler derivative must be
assigned to their common group before the specialization t=-1.
-/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries
variable {R k : Type*} [CommRing R] [Field k]

def f (M B : R) := 1 - C (M-B)*X
def h (M : R) := 1 - C M*X
def K (M B : R) := 1 - C (M+2*B)*X
def g (t : R) := C (1+t)*X
def r (M B : R) := f M B ^ 2 * K M B
def A (M B t : R) := f M B ^ 2 * X + 2*f M B*(h M-f M B)*g t
def D (M B t : R) := 2*f M B*X*g t + (h M-2*f M B)*g t^2
def N (t : R) := 3*X*g t^2-2*g t^3

def Formula (M B t : R) (L : R⟦X⟧) :=
  L*r M B^3 = -(N t*r M B^2 - 3*A M B t*D M B t*r M B + 2*A M B t^3)

variable {M B t : R} {L : R⟦X⟧}

theorem Formula.map {S : Type*} [CommRing S] (φ : R →+* S) (hf : Formula M B t L) :
    Formula (φ M) (φ B) (φ t) (PowerSeries.map φ L) := by
  have he := congrArg (PowerSeries.map φ) hf
  simp only [Formula,N,A,D,r,g,f,h,K,map_mul,map_sub,map_add,map_neg,map_pow,
    map_one,map_ofNat,map_X,map_C] at he ⊢
  exact he

theorem r_unit (M B : R) : IsUnit (r M B) :=
  isUnit_iff_constantCoeff.mpr (by simp [r,f,K])

theorem exists_formula (M B t : R) : ∃! L, Formula M B t L := by
  have hu := (r_unit M B).pow 3
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  let z := -(N t*r M B^2 - 3*A M B t*D M B t*r M B + 2*A M B t^3)
  refine ⟨z*v, ?_, ?_⟩
  · change z*v*r M B^3 = z
    rw [mul_assoc,hv,mul_one]
  · intro y hy
    apply hu.mul_right_cancel
    rw [mul_assoc,hv,mul_one]
    exact hy

theorem Formula.lift {S : Type*} [CommRing S] (φ : R →+* S) {L : S⟦X⟧}
    (hf : Formula (φ M) (φ B) (φ t) L) :
    ∃ l : R⟦X⟧, Formula M B t l ∧ PowerSeries.map φ l = L := by
  obtain ⟨l,hl,_⟩ := exists_formula M B t
  exact ⟨l,hl,(exists_formula ..).unique (hl.map φ) hf⟩

theorem Formula.specialize (φ : R →+* k) (ht : φ t = -1) (hf : Formula M B t L) :
    PowerSeries.map φ L = third (φ M+2*φ B) := by
  have hu := r_unit (φ M) (φ B)
  apply (hu.pow 3).mul_right_cancel
  have hg : g (φ t) = 0 := by simp [g,ht]
  have hh := hf.map φ
  rw [Formula] at hh
  rw [hh,N,A,D,hg]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    mul_zero,sub_zero,add_zero,third,map_neg,map_ofNat]
  have he : (K (φ M) (φ B)*geo (φ M+2*φ B))^3 = 1 := by
    rw [K,geo_identity,one_pow]
  unfold r
  linear_combination 2 * f (φ M) (φ B)^6 * X^3 * he

theorem Formula.third (φ : R →+* k) (ht : φ t = -1) (hf : Formula M B t L) :
    φ (coeff 3 L) = -2 := by
  rw [← coeff_map,hf.specialize φ ht,ReversalMixed.third,coeff_C_mul,
    coeff_mul_X_pow _ 3 0,coeff_zero_eq_constantCoeff,map_pow]
  simp [geo]

section Polynomials
open Polynomial
open Decay Decay.PoleGroup
open scoped Polynomial

def nPoly (M B t : R) : R[X] :=
  let a := factor (M-B)
  let b := factor M
  let c := Polynomial.C (1+t)*Polynomial.X
  let d := a^2 * factor (M+2*B)
  let u := a^2*Polynomial.X + 2*a*(b-a)*c
  let v := 2*a*Polynomial.X*c + (b-2*a)*c^2
  let w := 3*Polynomial.X*c^2-2*c^3
  Neg.neg (w*d^2-3*u*v*d+2*u^3)

def dPoly (M B : R) : R[X] := (factor (M-B)^2*factor (M+2*B))^3

set_option maxHeartbeats 2000000 in
theorem degree_nPoly (M B t : R) : (nPoly M B t).natDegree ≤ 9 := by
  dsimp only [nPoly,factor]
  rw [natDegree_neg]
  compute_degree!

theorem Formula.polynomial (hf : Formula M B t L) :
    L * (dPoly M B : R⟦X⟧) = (nPoly M B t : R⟦X⟧) := by
  rw [← coeToPowerSeries.ringHom_apply,← coeToPowerSeries.ringHom_apply]
  simp only [dPoly,nPoly,factor,map_pow,map_neg,map_sub,map_mul,map_add,map_one,map_ofNat]
  simp only [coeToPowerSeries.ringHom_apply, coe_X, coe_C]
  simp only [Formula,N,A,D,r,f,K,h,g,map_sub,map_add,map_mul,map_one,map_ofNat] at hf
  exact hf

variable [Nontrivial R]

theorem factor_degree {u : R} (hu : IsUnit u) : (factor u).natDegree = 1 := by
  unfold factor
  rw [natDegree_sub_eq_right_of_natDegree_lt (by
    rw [natDegree_one, natDegree_C_mul_X u hu.ne_zero]; decide), natDegree_C_mul_X u hu.ne_zero]

/-- Remove the coefficient at infinity. The argument uses only a unit
leading coefficient and works in the presence of zero divisors. -/
theorem subtract_constant {p q : R[X]} (hu : IsUnit q.leadingCoeff)
    (hpq : p.natDegree ≤ q.natDegree) (he : L*(q : R⟦X⟧) = (p : R⟦X⟧)) :
    ∃ u : R, Proper q (L - PowerSeries.C u) := by
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  let u := p.coeff q.natDegree * v
  refine ⟨u, p-Polynomial.C u*q, ?_,?_⟩
  · rw [sub_mul,he,coe_sub,coe_mul,coe_C]
  · rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hu.ne_zero),degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl|hm
    · rw [coeff_natDegree,show u = _ from rfl,mul_assoc,hv,mul_one,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hpq.trans_lt hm),coeff_eq_zero_of_natDegree_lt hm,
      mul_zero,sub_zero]

variable [CharP k 3]

theorem Formula.left (φ : R →+* k) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (hc : φ M - φ B ≠ 0) (hf : Formula M B t L) :
    PowerSeries.X * PowerSeries.derivative L ∈ (ofResidue φ units hc).split.left := by
  let G := ofResidue φ units hc
  have hm : φ (M-B) = φ M-φ B := map_sub φ _ _
  have hk : φ (M+2*B) = φ M-φ B := by
    have h3 : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
    rw [map_add,map_mul,map_ofNat]
    linear_combination φ B*h3
  have ha : factor (M-B) ∈ G.pole := factor_mem φ units hc hm
  have hb : factor (M+2*B) ∈ G.pole := factor_mem φ units hc hk
  have hd := G.pole.mul_mem (G.pole.pow_mem ha 2) hb
  have hq : dPoly M B ∈ G.pole := G.pole.pow_mem hd 3
  have he : (dPoly M B).natDegree = 9 := by
    rw [dPoly,natDegree_pow' ((G.lead _ hd).pow 3).ne_zero,
      natDegree_mul' (((G.lead _ (G.pole.pow_mem ha 2)).mul (G.lead _ hb)).ne_zero),
      natDegree_pow' ((G.lead _ ha).pow 2).ne_zero,
      factor_degree (units _ (hm ▸ hc)), factor_degree (units _ (hk ▸ hc))]
  obtain ⟨u,hu⟩ := subtract_constant (G.lead _ hq) (by rw [he]; exact degree_nPoly _ _ _) hf.polynomial
  have hmem := G.left_euler (G.left_iff.mpr ⟨_,hq,hu⟩)
  rw [map_sub, PowerSeries.derivative_C,sub_zero] at hmem
  exact hmem

end Polynomials
end Turns.ReversalMixed.Third
