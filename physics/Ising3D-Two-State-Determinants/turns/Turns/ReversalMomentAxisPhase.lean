import Turns.ReversalMomentAxisSingle
import Turns.ReversalMomentAxisFaceCT

/-!
# First two coefficients of the inactive axes

The factor for an inactive axis with phase ζ is
v (2−ζ−ζ⁻¹) + (1−v)².  Thus its zero and first coefficients at v(0)=1
come just from the first summand.  This argument holds for all powers.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open AddMonoidAlgebra (single singleZeroRingHom)
open scoped LaurentPolynomial

variable {K : Type*} [Field K]

def inactiveD (v : K⟦X⟧) (i : ℤ × ℤ) : Inactive K :=
  single 0 (1+v^2) - (single i v + single (-i) v)

def inactiveC (K : Type*) [Field K] : K →+* Inactive K :=
  singleZeroRingHom.comp C

@[simp] theorem inactiveC_apply (a : K) : inactiveC K a = single 0 (C a) := rfl

theorem rootA_eq (p e : K) (v : K⟦X⟧) :
    rootA p e v = -(2*inactiveC K p + 8*inactiveC K e) +
      inactiveC K e * (inactiveD v (1,0) + inactiveD v (0,1)) := by
  have h2 : (2 : Inactive K) = single 0 2 := map_ofNat singleZeroRingHom 2 |>.symm
  have h8 : (8 : Inactive K) = single 0 8 := map_ofNat singleZeroRingHom 8 |>.symm
  have he : 2*C e*(1+v^2) = C e*(1+v^2)+C e*(1+v^2) := by ring
  simp only [rootA, he, map_neg, map_add, map_mul, map_ofNat, inactiveD,
    inactiveC_apply, h2, h8, mul_add, mul_sub, AddMonoidAlgebra.single_mul_single,
    zero_add, AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_neg,
    show -((1,0) : ℤ × ℤ) = (-1,0) by decide, show -((0,1) : ℤ × ℤ) = (0,-1) by decide]
  ring

variable {R : Type*} [CommRing R]

open AddMonoidAlgebra (mapDomainRingHom)
private theorem map_pair_ct (f g : R[T;T⁻¹]) :
    (mapDomainRingHom R (.inl ℤ ℤ) f * mapDomainRingHom R (.inr ℤ ℤ) g).coeff 0 =
      f.coeff 0 * g.coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hh]
  | single i x =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hh]
    | single j y =>
      simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
        Prod.ext_iff]
      split_ifs <;> simp_all

private theorem phase_div (v : K⟦X⟧) (i : ℤ →+ ℤ × ℤ) (m : ℕ) :
    (single 0 ((1-v)^2) : Inactive K) ∣
      inactiveD v (i 1) ^ m -
      single 0 (v^m) * mapDomainRingHom K⟦X⟧ i (phaseD K⟦X⟧ ^ m) := by
  rw [map_pow, show single 0 (v^m) = (single 0 v : Inactive K)^m by
    rw [AddMonoidAlgebra.single_pow, smul_zero], ← mul_pow]
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
  have h2 : (2 : Inactive K) = single 0 2 := map_ofNat singleZeroRingHom 2 |>.symm
  have h : (1-v)^2 = (1+v^2)-v*2 := by ring
  simp only [phaseD, inactiveD, map_sub, map_ofNat, LaurentPolynomial.T,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_neg, h2, h,
    mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, zero_add,
    AddMonoidAlgebra.single_sub]
  convert dvd_refl (single 0 (1+v^2) - single 0 (v*2) : Inactive K) using 1
  ring

private theorem phase_pair_div (v : K⟦X⟧) (m n : ℕ) :
    (1-v)^2 ∣ (inactiveD v (1,0)^m * inactiveD v (0,1)^n).coeff 0 -
      v^(m+n) * ((Nat.centralBinom m : K⟦X⟧) * (Nat.centralBinom n : K⟦X⟧)) := by
  let M := mapDomainRingHom K⟦X⟧ (.inl ℤ ℤ) (phaseD K⟦X⟧ ^ m)
  let N := mapDomainRingHom K⟦X⟧ (.inr ℤ ℤ) (phaseD K⟦X⟧ ^ n)
  have h : (single 0 ((1-v)^2) : Inactive K) ∣
      (inactiveD v (1,0)^m * inactiveD v (0,1)^n) - single 0 (v^(m+n)) * (M*N) := by
    have he : (single 0 (v^(m+n)) : Inactive K) = single 0 (v^m) * single 0 (v^n) := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, pow_add]
    rw [he, mul_mul_mul_comm (single 0 (v^m)) _ M N]
    have h₁ : (single 0 ((1-v)^2) : Inactive K) ∣
        inactiveD v (1,0)^m - single 0 (v^m) * M := phase_div v (.inl ℤ ℤ) m
    have h₂ : (single 0 ((1-v)^2) : Inactive K) ∣
        inactiveD v (0,1)^n - single 0 (v^n) * N := phase_div v (.inr ℤ ℤ) n
    convert dvd_add (dvd_mul_of_dvd_left h₁ (inactiveD v (0,1)^n))
      (dvd_mul_of_dvd_right h₂ (single 0 (v^m) * M)) using 1
    ring
  obtain ⟨Z,hZ⟩ := h
  have hh := congrArg (fun P : Inactive K => P.coeff 0) hZ
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single_zero_mul,
    M, N, map_pair_ct, phaseD_ct] at hh
  exact ⟨Z.coeff 0, hh⟩

theorem inactive_ct (a : K) (v : K⟦X⟧) (hv : constantCoeff v = 1)
    (hv' : 2*coeff 1 v = -1) (m n : ℕ) :
    let F := (inactiveC K a * (inactiveD v (1,0)^m * inactiveD v (0,1)^n)).coeff 0
    let L := a * ((Nat.centralBinom m : K) * (Nat.centralBinom n : K))
    constantCoeff F = L ∧ 2*coeff 1 F = -((m+n : ℕ):K) * L := by
  obtain ⟨Z,hZ⟩ := phase_pair_div v m n
  let Y : K := (Nat.centralBinom m : K) * (Nat.centralBinom n : K)
  have he : (inactiveD v (1,0)^m * inactiveD v (0,1)^n).coeff 0 =
      (1-v)^2 * Z + v^(m+n) * C Y := by
    rw [show C Y = (Nat.centralBinom m : K⟦X⟧) * (Nat.centralBinom n : K⟦X⟧) by
      rw [show Y = _ from rfl, map_mul, map_natCast, map_natCast]]
    exact sub_eq_iff_eq_add.mp hZ
  dsimp only
  rw [inactiveC_apply, AddMonoidAlgebra.coeff_single_zero_mul, he, coeff_C_mul,
    map_add (coeff 1), coeff_mul_C, coeff_one_mul, coeff_one_pow, coeff_one_pow]
  simp only [map_mul, map_add, map_sub, map_one, map_pow, hv, sub_self, zero_pow (by decide : 2 ≠ 0),
     Nat.reduceSub, pow_one, mul_zero, zero_mul, zero_add, one_pow, mul_one, one_mul,
     constantCoeff_C]
  refine ⟨rfl,?_⟩
  change _ = -((m+n:ℕ):K) * (a*Y)
  linear_combination ((m+n:ℕ):K) * a * Y * hv'

end Turns.ReversalMoment.Cone
