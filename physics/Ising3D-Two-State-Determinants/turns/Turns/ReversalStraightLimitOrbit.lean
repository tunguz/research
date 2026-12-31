import Turns.ReversalStraightLimitGeneral
import Mathlib.Data.Fin.VecNotation

/-!
# Integral orbit division at every bond order

The three-axis determinant is invariant under axis rotation and simultaneous
reversal. Split the Euler derivative into the six images of one marked
ray. This gives a factor six in the projected ghost over an arbitrary
commutative ring, including rings in which six vanishes.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary.Orbit
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

def rot : Site →+ Site where
  toFun x := ![x 2,x 0,x 1]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl

def revSite : Site →+ Site where
  toFun x := -x
  map_zero' := neg_zero
  map_add' := neg_add

def nextAxis : Fin 3 → Fin 3 := ![1,2,0]

theorem rot_step (i : Fin 3) : rot (step (i,true)) = step (nextAxis i,true) := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem rot_injective : Function.Injective rot := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 0

abbrev permute (f : Site →+ Site) : Series A →+* Series A :=
  PowerSeries.map (AddMonoidAlgebra.mapDomainRingHom A f)

theorem origin_permute {f : Site →+ Site} (hf : Function.Injective f)
    (n : ℕ) (P : Series A) : origin n (permute f P) = origin n P := by
  rw [origin_def,permute,coeff_map,origin_def]
  generalize coeff n P = p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb]
  | single i a =>
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply,Finsupp.single_apply]
    have he : f i = 0 ↔ i = 0 := (hf.eq_iff' (map_zero _))
    simp [he]

theorem permute_shift (f : Site →+ Site) (d : A) :
    permute f (shift d) = shift d := by
  rw [shift,constantPhase,map_mul,map_C,map_pow,map_X,permute,map_mul,map_C,map_pow,map_X]
  change C ((AddMonoidAlgebra.mapDomainRingHom A f) (AddMonoidAlgebra.single 0 d)) * X^2 =
    C (AddMonoidAlgebra.single 0 d) * X^2
  rw [AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single,map_zero]

def ray (r : A) (u : Site) : Series A := C (AddMonoidAlgebra.single u r) * X

theorem permute_ray (f : Site →+ Site) (r : A) (u : Site) :
    permute f (ray r u) = ray r (f u) := by
  rw [ray,permute,map_mul,map_C,map_X,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single,ray]

theorem L_rays (r D : A) (i : Fin 3) :
    L r D i = 1 - ray r (step (i,true)) - ray r (-step (i,true)) + shift (r^2+D) := by
  rw [expand_L,map_add,ray,ray]; ring

theorem rot_L (r D : A) (i : Fin 3) :
    permute rot (L r D i) = L r D (nextAxis i) := by
  rw [L_rays,L_rays,map_add,map_sub,map_sub,map_one,permute_ray,permute_ray,
    map_neg,rot_step,permute_shift]

theorem rev_L (r D : A) (i : Fin 3) :
    permute revSite (L r D i) = L r D i := by
  rw [L_rays,map_add,map_sub,map_sub,map_one,permute_ray,permute_ray,permute_shift,
    map_neg,show revSite (step (i,true)) = -step (i,true) from rfl,neg_neg]
  ring

theorem rot_P3 (r D c : A) : permute rot (P3 r D c) = P3 r D c := by
  simp only [P3,map_sub,map_mul,map_pow,map_ofNat,map_add,rot_L,permute_shift]
  change L r D 1 * L r D 2 * L r D 0 - shift c^2 * (L r D 1 + L r D 2 + L r D 0) -
    2 * shift c^3 = _
  ring

theorem rev_P3 (r D c : A) : permute revSite (P3 r D c) = P3 r D c := by
  simp only [P3,map_sub,map_mul,map_pow,map_ofNat,map_add,rev_L,permute_shift]

theorem projected_permute {f : Site →+ Site} (hf : Function.Injective f)
    {P : Series A} (hp : constantCoeff P = 1) (he : permute f P = P)
    (n : ℕ) (Y : Series A) :
    origin n (permute f Y * invOfUnit P 1) = origin n (Y * invOfUnit P 1) := by
  have hi : permute f (invOfUnit P 1) = invOfUnit P 1 := by
    apply (isUnit_iff_constantCoeff.mpr (hp.symm ▸ isUnit_one) : IsUnit P).mul_right_cancel
    conv_lhs => arg 2; rw [← he]
    rw [← map_mul,invOfUnit_mul _ _ hp,map_one]
  rw [← hi,← map_mul,origin_permute hf,hi]

/-- One of the six marked rays. -/
def mark (r D c : A) : Series A :=
  (shift (r^2+D) - ray r (step (0,true))) * (L r D 1*L r D 2 - shift c ^ 2)
    - 2 * shift c ^ 2 * L r D 0 - 2 * shift c ^ 3

def axisMark (r D c : A) (i j k : Fin 3) : Series A :=
  (X * derivative (L r D i)) * (L r D j*L r D k - shift c ^ 2)
    - 4 * shift c ^ 2 * L r D i - 4 * shift c ^ 3

theorem derivative_L (r D : A) (i : Fin 3) :
    X * derivative (L r D i) = L r D i + shift (r^2+D) - 1 := by
  rw [expand_L,shift,constantPhase,map_mul,map_C,map_pow,map_X,map_add,map_sub,
    derivative_one,Derivation.leibniz,Derivation.leibniz,derivative_pow]
  norm_num [smul_eq_mul]
  ring

theorem two_marks (r D c : A) :
    mark r D c + permute revSite (mark r D c) = axisMark r D c 0 1 2 := by
  simp only [mark,map_sub,map_mul,map_pow,map_ofNat,rev_L,permute_shift,permute_ray,
    axisMark,derivative_L,show revSite (step (0,true)) = -step (0,true) from rfl]
  rw [L_rays r D 0]; ring

theorem rotate_axis (r D c : A) (i j k : Fin 3) :
    permute rot (axisMark r D c i j k) =
      axisMark r D c (nextAxis i) (nextAxis j) (nextAxis k) := by
  simp only [axisMark,derivative_L,map_sub,map_mul,map_pow,map_ofNat,map_add,map_one,
    rot_L,permute_shift]

theorem derivative_shift (d : A) : X * derivative (shift d) = 2 * shift d := by
  rw [shift,constantPhase,map_mul,map_C,map_pow,map_X,Derivation.leibniz,derivative_pow]
  norm_num [smul_eq_mul]
  ring

theorem derivative_P3 (r D c : A) :
    X * derivative (P3 r D c) =
      axisMark r D c 0 1 2 + axisMark r D c 1 2 0 + axisMark r D c 2 0 1 := by
  have h2 : derivative (2 : Series A) = 0 := by
    rw [show (2 : Series A) = 1+1 by ring,map_add,derivative_one,zero_add]
  unfold P3 axisMark
  simp only [map_sub,Derivation.leibniz,derivative_pow,h2,smul_eq_mul,map_add]
  norm_num
  linear_combination -(2*shift c*(L r D 0 + L r D 1 + L r D 2) +
    6*shift c^2) * derivative_shift c

theorem orbit_six (r D c : A) (n : ℕ) :
    coeff n (V (P3 r D c)) = 6 * origin n (mark r D c * invOfUnit (P3 r D c) 1) := by
  let q := axisMark r D c 0 1 2
  have h : X * derivative (P3 r D c) = q + permute rot q + permute rot (permute rot q) := by
    unfold q
    rw [derivative_P3,rotate_axis,rotate_axis]
    rfl
  rw [coeff_V,logarithmic,mul_comm (invOfUnit _ _),← mul_assoc,h,add_mul,add_mul,
    map_add,map_add]
  have hr := projected_permute rot_injective (P3_one r D c) (rot_P3 r D c) n
  have hv := projected_permute (f := revSite) (fun _ _ h => neg_injective h)
    (P3_one r D c) (rev_P3 r D c) n
  rw [hr,hr,hr]
  unfold q
  rw [← two_marks,add_mul,map_add,hv]
  ring

end Turns.Reversal.Straight.Boundary.Orbit

namespace Turns.Reversal.Straight.Boundary
open PowerSeries LaurentNorm
variable {A : Type*} [CommRing A] {r D E c : A} {N : A⟦X⟧}

/-- No division in the coefficient ring. The marked-ray expression
represents the divided logarithmic derivative at *all* bond degrees. -/
def dividedEuler (r D E c : A) : A⟦X⟧ :=
  projected (Orbit.mark r D c * invOfUnit (P3 r D c) 1) +
    V (P2 r (D-E) (c+E)) + 2 * (V (L r (D-2*E) 0) + V (L r D 0)) -
    V (P2 r D c) - 4 * V (L r (D-E) 0)

theorem ProjectedNorm.all_orders (h : ProjectedNorm r D E c N) :
    euler N = 6 * dividedEuler r D E c := by
  have h3 : V (P3 r D c) =
      6 * projected (Orbit.mark r D c * invOfUnit (P3 r D c) 1) := by
    ext n
    rw [coeff_num',projected,coeff_mk,Orbit.orbit_six]
  have hd := h.deriv
  rw [h3] at hd
  unfold dividedEuler
  linear_combination hd

theorem ProjectedNorm.all_coeffs (h : ProjectedNorm r D E c N) (n : ℕ) :
    6 * coeff n (dividedEuler r D E c) = coeff n (euler N) := by
  rw [h.all_orders,coeff_num']

end Turns.Reversal.Straight.Boundary
