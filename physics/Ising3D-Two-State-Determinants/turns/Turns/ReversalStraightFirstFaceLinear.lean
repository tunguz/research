import Turns.ReversalStraightFirstFaceSimple
import Turns.ReversalProjectionLeading

/-! # First variation of the actual three-axis projected tensor

We expand jointly in p, E, q, ℓ′ and B, leaving a = ρ/Y as a separate
variable. The shape of the denominator follows by taking the parameter
constant term. The numerator is polynomial in Y by the formal derivative
identity, with all powers of a retained.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree

variable {R : Type*} [CommRing R]

abbrev TSeries (R : Type*) [CommRing R] := Double R⟦X⟧

structure Nice (F : TSeries R) : Prop where
  good : Good F
  poly : Pole.Poly F

namespace Nice
variable {F G : TSeries R}
theorem add (hf : Nice F) (hg : Nice G) : Nice (F+G) :=
  ⟨hf.good.add hg.good,hf.poly.add hg.poly⟩
theorem sub (hf : Nice F) (hg : Nice G) : Nice (F-G) :=
  ⟨hf.good.sub hg.good,hf.poly.sub hg.poly⟩
theorem mul (hf : Nice F) (hg : Nice G) : Nice (F*G) :=
  ⟨hf.good.mul hg.good,hf.poly.mul hg.poly⟩
theorem pow (hf : Nice F) (j : ℕ) : Nice (F^j) := ⟨hf.good.pow j,hf.poly.pow j⟩
theorem one : Nice (1 : TSeries R) := ⟨good_one,Pole.Poly.one⟩
theorem two : Nice (2 : TSeries R) := by rw [← one_add_one_eq_two]; exact one.add one
theorem Y : Nice (X : TSeries R) := ⟨good_X,Pole.Poly.X⟩
theorem c (P : Phases R⟦X⟧) (h : Bounded P 0) : Nice (C (C P)) :=
  ⟨good_C (low_C h),Pole.Poly.const _⟩
theorem mark (P : Phases R⟦X⟧) (h : Bounded P 1) : Nice (C (C P)*C X) :=
  ⟨by rw [← map_mul C]; exact good_C (low_once h),(Pole.Poly.const _).mul (Pole.Poly.const _)⟩
theorem t : Nice (C X : TSeries R) := by
  simpa using mark 1 ((bounded_one (R := R⟦X⟧)).mono (Nat.zero_le 1))
end Nice

namespace Joint

def scalar (R : Type*) [CommRing R] : R →+* TSeries R :=
  (C.comp C).comp (Pole.scalar R)

def φ (R : Type*) [CommRing R] : Phases (TSeries R) →+* TSeries R :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _) ((C.comp C).toMonoidHom.comp
    (AddMonoidAlgebra.of R⟦X⟧ Exponents)) fun _ _ => Commute.all _ _

theorem φ_const (x : TSeries R) : φ R (const x) = x := by
  rw [φ,const,AddMonoidAlgebra.liftNCRingHom_single]
  simp
  change x * C (C (1 : Phases R⟦X⟧)) = x
  rw [map_one,map_one,mul_one]

theorem φ_V (i : Fin 3) : φ R (V i) = C (C (V i)) := by
  rw [φ,V,AddMonoidAlgebra.liftNCRingHom_single,map_one,one_mul]
  rfl

theorem φ_W (i : Fin 3) : φ R (W i) = C (C (W i)) := by
  rw [φ,W,AddMonoidAlgebra.liftNCRingHom_single,map_one,one_mul]
  rfl

def aux (R : Type*) [CommRing R] : TSeries R := C (C (const X))
def data (p E ℓ' B q : R) : Input (TSeries R) :=
  ⟨aux R,1,scalar R B * C X,X * aux R,scalar R (ℓ'-2*q) * C X,
    scalar R p,scalar R q,scalar R E⟩

def determinant (p E ℓ' B q : R) : TSeries R :=
  Input.Formula.value (data p E ℓ' B q) (φ R) X (C X)

theorem scalar_nice (x : R) : Nice (scalar R x) := Nice.c _ (cc _)
theorem aux_nice : Nice (aux R) := Nice.c _ (cc _)

variable (p E ℓ' B q : R)

local notation "D" => data p E ℓ' B q
local notation "ψ" => φ R

theorem w_nice (i : Fin 3) : Nice (ψ ((D).w i)) := by
  rw [Input.w,map_sub,φ_const,φ_V]
  exact (Nice.one.add aux_nice).sub (Nice.c _ (vc i))

theorem S_nice (i : Fin 3) : Nice (ψ ((D).S i)*C X) := by
  rw [Input.S,map_mul,map_pow,map_sub,φ_const,φ_W,mul_assoc]
  exact (((w_nice _ _ _ _ _ _).sub Nice.two).pow 2).mul (Nice.mark _ (wc _))

theorem pair_nice (i j : Fin 3) : Nice (ψ ((D).pair i j)*C X) := by
  rw [Input.pair_identity,map_sub,map_add,map_mul,map_mul,map_add,map_one,
    φ_V,φ_V,φ_W,φ_W,sub_mul,add_mul,mul_assoc,mul_assoc]
  exact (((Nice.c _ (vc _)).mul (Nice.mark _ (wc _))).add
    ((Nice.c _ (vc _)).mul (Nice.mark _ (wc _)))).sub ((Nice.one.add Nice.one).mul Nice.t)

theorem L_nice (i : Fin 3) : Nice (Input.Formula.L D ψ X i) := by
  rw [Input.Formula.L,map_sub,map_mul,φ_const,φ_const]
  simp only [data,one_pow,mul_one,one_mul]
  exact Nice.one.add (Nice.Y.mul ((Nice.Y.mul aux_nice).sub (w_nice _ _ _ _ _ i)))

theorem H_nice (i : Fin 3) : Nice (Input.Formula.H D ψ X (C X) i) := by
  rw [Input.Formula.H,map_sub,map_mul,φ_const,φ_const,sub_mul,mul_assoc]
  exact (L_nice _ _ _ _ _ i).add (Nice.Y.mul
    ((((scalar_nice p).add ((Nice.two.mul (Nice.Y.mul aux_nice)).mul (scalar_nice E))).mul
      (S_nice _ _ _ _ _ i)).sub ((Nice.two.mul (scalar_nice p)).mul Nice.t)))

theorem F_nice (i : Fin 3) : Nice (Input.Formula.F D ψ X (C X) i) := by
  rw [Input.Formula.F,map_add,map_mul,φ_const,φ_const,map_sub,map_mul,φ_const,φ_const,sub_mul,mul_assoc]
  exact ((L_nice _ _ _ _ _ i).add (Nice.Y.mul
    ((((scalar_nice B).mul Nice.t).mul (w_nice _ _ _ _ _ i)).add ((scalar_nice _).mul Nice.t)))).add
    (Nice.Y.mul (((((scalar_nice p).add (scalar_nice q)).add ((Nice.Y.mul aux_nice).mul
    (scalar_nice E))).mul (S_nice _ _ _ _ _ i)).sub (((Nice.two.mul (scalar_nice p)).add
    (Nice.two.mul (scalar_nice q))).mul Nice.t)))

theorem cross_nice (i j : Fin 3) : Nice (Input.Formula.pairTerm D ψ X (C X) i j) := by
  rw [Input.Formula.pairTerm,map_mul,φ_const,mul_assoc]
  exact (Nice.Y.pow 2).mul (((scalar_nice E).mul ((Nice.one.sub aux_nice).pow 2)).mul
    (pair_nice _ _ _ _ _ i j))

theorem nice : Nice (determinant p E ℓ' B q) := by
  have h := H_nice p E ℓ' B q
  have f := F_nice p E ℓ' B q
  have d (i j k : Fin 3) : Nice (Input.Formula.delta D ψ X (C X) i j k) :=
    ((((h i).sub (f i)).mul (f j)).mul (f k)).sub ((cross_nice _ _ _ _ _ i j).mul (f k))
  exact (((((f 0).mul (f 1)).mul (f 2)).add (d 0 1 2)).add (d 1 2 0)).add (d 2 0 1)

theorem constant : constantCoeff (determinant p E ℓ' B q) = 1 := by
  simp [determinant,Input.Formula.value,Input.Formula.delta,Input.Formula.H,Input.Formula.F,
    Input.Formula.L,Input.Formula.pairTerm]


def slice₀ : TSeries R →+* PS R := PowerSeries.map constantCoeff

theorem slice_aux : slice₀ (aux R) = a R := by simp [slice₀,a,aux]

theorem slice_L (i : Fin 3) : slice₀ (Input.Formula.L D ψ X i) = L R i := by
  simp only [Input.Formula.L,Input.w,map_sub,map_mul,φ_const,φ_V,data,one_pow,mul_one,one_mul]
  simp only [slice₀,aux,a,L,map_add,map_mul,map_sub,map_one,PowerSeries.map_X,PowerSeries.map_C,
    constantCoeff_C]
  ring

theorem slice :
    slice₀ (determinant p E ℓ' B q) = L R 0 * L R 1 * L R 2 := by
  have ht : slice₀ (C X : TSeries R) = 0 := by simp [slice₀]
  have hh (i : Fin 3) : slice₀ (Input.Formula.H D ψ X (C X) i) = L R i := by
    rw [Input.Formula.H,map_add,slice_L,map_mul,map_mul,ht,mul_zero,mul_zero,add_zero]
  have hf (i : Fin 3) : slice₀ (Input.Formula.F D ψ X (C X) i) = L R i := by
    rw [Input.Formula.F,map_add,map_add,slice_L,map_mul,map_mul,map_mul,ht,mul_zero,
      mul_zero,add_zero,map_add ψ,map_mul ψ,φ_const,φ_const]
    simp only [data,map_add,map_mul,ht,mul_zero,zero_mul,add_zero]
  simp only [determinant,Input.Formula.value,Input.Formula.delta,Input.Formula.pairTerm,
    map_add,map_mul,map_sub,hh,hf,ht,mul_zero,zero_mul,sub_self,add_zero]

variable [Algebra ℚ R]

def logRow : PS R :=
  coeff 1 (transpose _ (logOf (determinant p E ℓ' B q)))

theorem bound : Bound 1 (logRow p E ℓ' B q) := by
  intro j
  rw [logRow,coeff_transpose]
  exact (nice p E ℓ' B q).good.log (constant p E ℓ' B q) j 1

theorem clear_of {k : Type*} [CommRing k] [Algebra ℚ k] (F : k⟦X⟧⟦X⟧)
    (hF : constantCoeff F = 1) (hp : Pole.Poly F) :
    Pole.Poly (coeff 1 (transpose k (logOf F)) * PowerSeries.map constantCoeff F) := by
  have h := (Turns.Projection.Jet.Face.rows (k := k⟦X⟧)
    (Turns.Projection.Jet.Face.transpose_derivative (k := k) F hF)).1
  rw [transpose_constant] at h
  rw [h]
  exact hp.slice 1

theorem clear :
    Pole.Poly (logRow p E ℓ' B q * (L R 0 * L R 1 * L R 2)) := by
  rw [← slice p E ℓ' B q]
  exact clear_of _ (constant p E ℓ' B q) (nice p E ℓ' B q).poly

def activeRow (m r : ℕ) : R⟦X⟧ := output m r (logRow p E ℓ' B q)

theorem simple_all (r : ℕ) : Pole.Poly (activeRow p E ℓ' B q 1 r * (1-X)) :=
  simple (bound p E ℓ' B q) (clear p E ℓ' B q) r

theorem higher (m r : ℕ) (hm : 1 < m) (hm' : m ≤ 3) :
    activeRow p E ℓ' B q m r = 0 := by
  ext1 j
  rw [activeRow,output,coeff_mk,map_zero]
  change coeff r (active (omegaSeries R) (xi R) _ m) = 0
  rw [active_vanish _ _ (fun i hi => by simp [xi_eq,not_lt_of_ge hi])
    (bound p E ℓ' B q j) hm hm',map_zero]

end Joint
end Turns.Reversal.Straight.First.Face

