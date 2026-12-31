import Turns.ReversalStraightSigned
import Turns.ReversalStraightLimitNatural
import Turns.ReversalProjectionMomentsTensor

/-! # Active projection on the limiting face

Use polynomial variables for the inverses of the active phases. Neither
evaluation at zero nor at one is applied to the original Laurent ring.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary.Active
open PowerSeries LaurentNorm ProjectionMoments
variable {A : Type*} [CommRing A]

abbrev P (A : Type*) [CommRing A] := MvPolynomial (Fin 3) A

def invExponent : (Fin 3 →₀ ℕ) →+ Exponents where
  toFun d := (-↑(d 0),-↑(d 1),-↑(d 2))
  map_add' d e := by simp [Prod.mk_add_mk,add_comm]
  map_zero' := by simp

def phases : P A →+* Phases A := AddMonoidAlgebra.mapDomainRingHom A invExponent

theorem phases_monomial (d : Fin 3 →₀ ℕ) (a : A) :
    phases (MvPolynomial.monomial d a) = AddMonoidAlgebra.single (invExponent d) a :=
  AddMonoidAlgebra.mapDomain_single

def w (A : Type*) [CommRing A] (j : ℤ) := constantCoeff (omegaSeries A j)
def z (A : Type*) [CommRing A] (j : ℤ) := constantCoeff (xi A j)

theorem w_eq (j : ℤ) : w A j = 1 := by
  rw [w,← coeff_zero_eq_constantCoeff_apply,omega_coeff]
  simp

theorem z_eq (m : ℕ) : z A (-↑m) = (0:A)^m - 1 := by
  rw [z,xi_eq]
  cases m with
  | zero => simp
  | succ m =>
    rw [ite_eq_left (by omega), map_neg, ← w, w_eq,zero_pow (by omega),zero_sub]

def atAxes (k : ℕ) (F : P A) := active (w A) (z A) (phases F) k

theorem atAxes_add (k : ℕ) (F G : P A) :
    atAxes k (F + G) = atAxes k F + atAxes k G := by
  unfold atAxes active project
  rw [map_add,AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by intros; simp) (by intros; ring)

theorem atAxes_monomial (k : ℕ) (d : Fin 3 →₀ ℕ) (a : A) :
    atAxes k (MvPolynomial.monomial d a) =
      a * (if 1 ≤ k then (0:A)^(d 0)-1 else 1)
        * (if 2 ≤ k then (0:A)^(d 1)-1 else 1)
        * (if 3 ≤ k then (0:A)^(d 2)-1 else 1) := by
  simp only [atAxes,phases_monomial,active,project,AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [invExponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split_ifs <;> simp [w_eq,z_eq]

abbrev ev (a b c : A) := MvPolynomial.eval ![a,b,c]

theorem ev_monomial (a b c : A) (d : Fin 3 →₀ ℕ) (s : A) :
    ev a b c (MvPolynomial.monomial d s) = s * (a^(d 0) * (b^(d 1) * c^(d 2))) := by
  rw [ev,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [mul_assoc]

theorem atAxes_zero (F : P A) : atAxes 0 F = ev 1 1 1 F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a => simp [atAxes_monomial,ev_monomial]
  | add f g hf hg => rw [atAxes_add,map_add,hf,hg]

theorem atAxes_one (F : P A) : atAxes 1 F = ev 0 1 1 F - ev 1 1 1 F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a => simp [atAxes_monomial,ev_monomial]; ring
  | add f g hf hg => rw [atAxes_add,map_add,map_add,hf,hg]; ring

theorem atAxes_two (F : P A) :
    atAxes 2 F = ev 0 0 1 F - ev 0 1 1 F - ev 1 0 1 F + ev 1 1 1 F := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a => simp [atAxes_monomial,ev_monomial]; ring
  | add f g hf hg => simp only [atAxes_add,map_add,hf,hg]; ring

abbrev k (a : A) : P A := MvPolynomial.C a
def t (i : Fin 3) : Series (P A) := constantPhase (P A) (C (MvPolynomial.X i))

theorem ev_t (i : Fin 3) (a b c : A) :
    change (ev a b c) (t i) = constantPhase A (C (![a,b,c] i)) := by
  simp [t,change,constantPhase,AddMonoidAlgebra.mapRingHom_single,ev]

def one (r D E c : A) := T1 (k r) (k D) (k E) (k c) (t 0)
def two (r D E c : A) := T2 (k r) (k D) (k E) (k c) (t 0) (t 1)
def three (r D E c : A) := T3 (k r) (k D) (k E) (k c) (t 0) (t 1) (t 2)

variable (r D E c : A)

theorem ev_one (a b d : A) :
    PowerSeries.map (ev a b d) (V (one r D E c)) =
      V (T1 r D E c (constantPhase A (C a))) := by
  rw [map_V _ (by simp [one,T1_eq])]
  simp only [one,T1_eq,P2,map_add,map_sub,map_pow,map_mul,map_one,map_ofNat,
    change_L,change_shift, ev_t]
  simp [ev,k]

theorem ev_two (a b d : A) :
    PowerSeries.map (ev a b d) (V (two r D E c)) =
      V (T2 r D E c (constantPhase A (C a)) (constantPhase A (C b))) := by
  rw [map_V _ (by simp [two,T2_eq])]
  simp only [two,T2_eq,map_add,map_sub,map_mul,map_ofNat,change_L,change_shift,ev_t]
  simp [ev,k]

def projectedAxes (m : ℕ) (F : Series (P A)) : A⟦X⟧ :=
  PowerSeries.mk fun n => atAxes m (coeff n (V F))

theorem single_eq : projectedAxes 1 (one r D E c) =
    V (T1 r D E c 0) - V (T1 r D E c 1) := by
  ext n
  rw [projectedAxes,coeff_mk,atAxes_one,← coeff_map,← coeff_map,ev_one,ev_one]
  simp

theorem pair_eq : projectedAxes 2 (two r D E c) =
    V (T2 r D E c 0 0) - V (T2 r D E c 0 1) -
    V (T2 r D E c 1 0) + V (T2 r D E c 1 1) := by
  ext n
  rw [projectedAxes,coeff_mk,atAxes_two,← coeff_map,← coeff_map,← coeff_map,← coeff_map,
    ev_two,ev_two,ev_two,ev_two]
  simp

theorem triple_eq : projectedAxes 3 (three r D E c) = 0 := by
  have hv : V (1 : Series (P A)) = 0 := by
    ext n
    simp [coeff_V,logarithmic]
  ext n
  rw [projectedAxes,coeff_mk,three,T3_eq,hv,map_zero,map_zero]
  simp [atAxes,active,project]

def exposed : A⟦X⟧ :=
  V (T0 r D E c) + 6 * projectedAxes 1 (one r D E c) +
    12 * projectedAxes 2 (two r D E c) + 8 * projectedAxes 3 (three r D E c)

theorem exposed_eq : exposed r D E c = signed r D E c := by
  rw [exposed,single_eq,pair_eq,triple_eq,mul_zero,add_zero,signed]

theorem projected_of_exposed [IsDomain A] [CharZero A] {N : A⟦X⟧}
    (hN : constantCoeff N = 1) (he : euler N = exposed r D E c) :
    ProjectedNorm r D E c N :=
  projected_of_signed hN (he.trans (exposed_eq r D E c))

end Turns.Reversal.Straight.Boundary.Active
