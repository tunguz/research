import Turns.ReversalPolesTensor
import Turns.ReversalMixedScaleEnd

/-!
# Finite support of the mixed expansion at each pressure degree

The variables are the common amplitude of p,E,q, the radial variable
and the free remainder in twice the last trace. The radial power removed
from order 2n is n for every amplitude and remainder. The all-orders
support bound follows from the weighted constant term of the tensor.
-/

noncomputable section
namespace Turns.ReversalMixed.Raw
open Reversal.Poles Reversal.Poles.RepeatWalk MvPolynomial

abbrev Ind := ℕ × ℕ × ℕ

def equiv : Ind ≃ (Fin 3 →₀ ℕ) where
  toFun u := Finsupp.equivFunOnFinite.symm ![u.1,u.2.1,u.2.2]
  invFun d := (d 0,d 1,d 2)
  left_inv _ := rfl
  right_inv d := by
    apply Finsupp.ext; intro i
    fin_cases i <;> rfl

variable {R : Type*} [CommRing R]
abbrev Poly (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R

theorem sum_eval {K : Type*} [NormedField K] (φ : R →+* K) (u v w : R) (f : Poly R) :
    HasSum (fun i : Ind => φ (u ^ i.1 * (v ^ i.2.1 * w ^ i.2.2)) * φ (f.coeff (equiv i)))
      (φ (eval ![u,v,w] f)) := by
  let z : Fin 3 → R := ![u,v,w]
  have h (i : Ind) : φ (u ^ i.1 * (v ^ i.2.1 * w ^ i.2.2)) * φ (f.coeff (equiv i)) =
      φ (f.coeff (equiv i) * (equiv i).prod (fun j n => z j ^ n)) := by
    rw [Finsupp.prod_pow,Fin.prod_univ_three,map_mul,mul_comm]
    simp only [map_mul,z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_assoc]; rfl
  simp_rw [h]
  rw [eval_eq,map_sum]
  exact equiv.hasSum_iff.mpr (hasSum_sum_of_ne_finset_zero
    (f := fun d => φ (f.coeff d * d.prod (fun j n => z j ^ n)))
    (s := f.support) fun d dh => by simp [notMem_support_iff.mp dh])

def normalize (n : ℕ) (f : MvPolynomial (Fin 6) R) (y : Fin 6 → Poly R) : Poly R :=
  ∑ d ∈ f.support, C (f.coeff d) * X 1 ^ (Finsupp.weight Repeated.weight d - n) *
    d.prod (fun i a => y i ^ a)

theorem normalize_eval (n : ℕ) (f : MvPolynomial (Fin 6) R) (y : Fin 6 → Poly R)
    (h : ∀ d ∈ f.support, n ≤ Finsupp.weight Repeated.weight d) (z : Fin 3 → R) :
    z 1 ^ n * eval z (normalize n f y) =
      eval (fun i => z 1 ^ Repeated.weight i * eval z (y i)) f := by
  rw [normalize,map_sum,Finset.mul_sum,eval_eq _ f]
  refine Finset.sum_congr rfl ?_
  intro d hd
  simp only [map_mul,eval_C,map_pow,eval_X,Finsupp.prod,map_prod,mul_pow,
    Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum]
  have he : z 1 ^ (∑ i ∈ d.support, Repeated.weight i * d i) =
      z 1 ^ n * z 1 ^ (Finsupp.weight Repeated.weight d - n) := by
    rw [← pow_add,Nat.add_sub_of_le (h _ hd),Finsupp.weight_apply,Finsupp.sum]
    simp only [smul_eq_mul,Nat.mul_comm]
  rw [he]
  ring

def chart (v M B P E Q : R) : Fin 6 → Poly R :=
  ![C M, C B, C M + X 0 * C P, X 0 * C E, X 0 * C Q + X 1 * C M * C B,
    X 2 * C v + X 1 * C M * C B]

def column (v M B P E Q : R) (n : ℕ) : Poly R :=
  C v * normalize n ((integral v n).coeff 0) (chart v M B P E Q)

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} {x : RepeatScaled c K} {χ P E Q v : integers K}

theorem tuple (hv : 2*v = 1) (hp : p x = χ * P) (he : x.E = χ*E)
    (hq : q x = χ*Q) :
    let z := ![χ,x.ρ,l x]
    (integers K).subtype ∘ (fun i => z 1 ^ Repeated.weight i *
      eval z (chart v x.M x.B P E Q i)) = repeatTuple x.U x.V x.W := by
  have hd : x.M + χ*P = x.D := by rw [← hp, p]; ring
  have hg : χ*Q + x.ρ*x.M*x.B = x.G := by rw [← hq, q]; ring
  have hi : l x*v + x.ρ*x.M*x.B = x.I := by
    rw [l]
    linear_combination (x.I - x.ρ*x.M*x.B)*hv
  funext i
  fin_cases i <;>
    simp [Repeated.weight,chart,repeatTuple,hd,hg,hi,← he,x.a,x.b,x.d,x.e,x.g,x.i]

theorem input (x : RepeatScaled c K) : RepeatInput c x.s x.U x.V x.W := by
  have hs (u : integers K) : ‖(x.ρ:K)*u‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) u.property).trans_lt
      ((valnorm_lt _).mp x.rho_small)
  refine ⟨x.rows,x.ne,x.small,x.diff,x.a.symm ▸ hs _,x.b.symm ▸ hs _,x.d.symm ▸ hs _,?_,
    x.g.symm ▸ hs _,x.i.symm ▸ hs _,by simp [x.det]⟩
  rw [x.e,sq,mul_assoc]
  exact hs (x.ρ*x.E)

theorem weight_bound (hv : 2*v = 1) (n : ℕ) :
    ∀ d ∈ ((integral v n).coeff 0).support, n ≤ Finsupp.weight Repeated.weight d := by
  intro d hd
  apply tensorWalk.weights (K:=K) n d
  rw [W, show ((2:K)⁻¹) = (integers K).subtype v by
    apply inv_eq_of_mul_eq_one_right
    simpa only [map_mul,map_ofNat,map_one] using congrArg (integers K).subtype hv,
    ← map_integral_apply,Polynomial.coeff_map,mem_support_iff,coeff_map]
  exact (map_ne_zero_iff _ (integers K).subtype_injective).mpr (mem_support_iff.mp hd)

theorem push {K : Type*} [CommRing K] (φ : R →+* K)
    (z : Fin 6 → R) (f : MvPolynomial (Fin 6) R) :
    φ (eval z f) = eval (φ ∘ z) (MvPolynomial.map φ f) := by
  rw [eval_map,eval₂_eq,eval_eq,map_sum]
  simp only [map_mul,map_prod,map_pow,Function.comp_apply]

theorem scaled (hv : 2*v = 1) (hp : p x = χ * P) (he : x.E = χ*E)
    (hq : q x = χ*Q) (n : ℕ) (hn : 0 < n) :
    (integers K).subtype
      (eval ![χ,x.ρ,l x] (column v x.M x.B P E Q n)) =
      eval₂Hom (Int.castRingHom K) (compressed x.U x.V x.W)
        (reduced (2*n)) / (2*(x.ρ:K)^n) := by
  have hh : ((2:K)⁻¹) = (integers K).subtype v := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [map_mul,map_ofNat,map_one] using congrArg (integers K).subtype hv
  have hr : eval (repeatTuple x.U x.V x.W) ((W K n).coeff 0) =
      eval₂Hom (Int.castRingHom K) (compressed x.U x.V x.W) (reduced (2*n)) := by
    have hh := input_eq (input x)
    rw [x.det,sub_self] at hh
    rw [← Polynomial.eval₂_at_zero,W_eval _ hn.ne',hh,eval_reduced _ _ _ x.rows.reversal]
  have h₁ := normalize_eval n ((integral v n).coeff 0) (chart v x.M x.B P E Q)
    (weight_bound hv n) ![χ,x.ρ,l x]
  have h₂ := congrArg (integers K).subtype h₁
  rw [push,tuple hv hp he hq,← Polynomial.coeff_map, map_integral_apply,← hh] at h₂
  rw [← hr,column,map_mul,eval_C,map_mul,← hh]
  change _ = eval _ ((integral ((2:K)⁻¹) n).coeff 0) / _
  rw [← h₂,map_mul,map_pow]
  change _ = ((x.ρ:K)^n * _) / _
  have h := x.rho_ne
  field_simp

def normalized (v M B P E Q : R) (i : Ind) : PowerSeries R :=
  PowerSeries.mk fun n => (column v M B P E Q n).coeff (equiv i)

theorem trace (hv : 2*v = 1) (hp : p x = χ * P) (he : x.E = χ*E)
    (hq : q x = χ*Q) (n : ℕ) (hn : 0 < n) :
    HasSum (fun i : Ind =>
      (integers K).subtype (χ ^ i.1 * (x.ρ ^ i.2.1 * l x ^ i.2.2)) *
      (integers K).subtype (PowerSeries.coeff n (normalized v x.M x.B P E Q i)))
      (eval₂Hom (Int.castRingHom K) (compressed x.U x.V x.W)
        (reduced (2*n)) / (2*(x.ρ:K)^n)) := by
  rw [← scaled hv hp he hq n hn]
  simpa only [normalized,PowerSeries.coeff_mk] using
    sum_eval (integers K).subtype χ x.ρ (l x) (column v x.M x.B P E Q n)

end Turns.ReversalMixed.Raw
