import Turns.ReversalStraightLimitFactors
import Turns.ReversalStraightLimitSupport
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # Exact inverse moments of a straight factor -/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

def phase (r : A) (i : Fin 3) : Laurent A :=
  AddMonoidAlgebra.single (step (i,true)) r + AddMonoidAlgebra.single (-step (i,true)) r

def scalar (a : A) : Laurent A := AddMonoidAlgebra.singleZeroRingHom a

def disp (r D : A) (i : Fin 3) : Series A :=
  X * (C (phase r i) + C (scalar (-(r^2+D))) * X)

theorem L_disp (r D : A) (i : Fin 3) : L r D i = 1 - disp r D i := by
  rw [expand_L,disp,shift,constantPhase,map_mul,map_C,map_pow,map_X,
    scalar,map_neg,map_neg,phase]
  ring

theorem inverse_subst (r D : A) (i : Fin 3) :
    inverse r D i = PowerSeries.subst (disp r D i) (mk 1 : Series A) := by
  have hd : HasSubst (disp r D i) := HasSubst.of_constantCoeff_zero
    (show constantCoeff (disp r D i) = 0 by simp [disp])
  have e := congrArg (substAlgHom (R := Laurent A) hd) (mk_one_mul_one_sub_eq_one (Laurent A))
  rw [map_mul,map_sub,map_one,coe_substAlgHom hd] at e
  change PowerSeries.subst (disp r D i) (mk 1 : Series A) *
    (1-PowerSeries.subst (disp r D i) (X : Series A)) = 1 at e
  rw [subst_X hd, ← L_disp] at e
  apply (isUnit_iff_constantCoeff.mpr ((L_one r D i).symm ▸ isUnit_one) :
    IsUnit (L r D i)).mul_right_cancel
  rw [inverse,invOfUnit_mul _ _ (L_one _ _ _),e]

private theorem shift_coeff (V B : A) (m k : ℕ) :
    coeff k ((C V + C B * X)^m) = B^k * (V^(m-k) * (m.choose k : A)) := by
  have hc : rescale B (C V) = C V := by
    ext i
    cases i <;> simp
  have hp := coeff_rescale (((Polynomial.X + Polynomial.C V)^m : Polynomial A) : A⟦X⟧) B k
  rw [Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_C, Polynomial.coe_X,map_pow,map_add,hc,rescale_X,add_comm] at hp
  exact hp

/-- The m-th term of the geometric expansion has minimum bond degree m. -/
theorem inverse_coeff (r D : A) (i : Fin 3) (k n : ℕ) :
    coeff n (inverse r D i ^ (k+1)) =
    ∑ m ∈ Finset.range (n+1), (↑((k+m).choose k) : Laurent A) *
      (scalar (-(r^2+D))^(n-m) * (phase r i ^ (m-(n-m)) * (m.choose (n-m) : Laurent A))) := by
  have hd : HasSubst (disp r D i) := HasSubst.of_constantCoeff_zero
    (show constantCoeff (disp r D i) = 0 by simp [disp])
  have he : inverse r D i ^ (k+1) =
      PowerSeries.subst (disp r D i) (mk (fun m => ((k+m).choose k : Laurent A))) := by
    rw [inverse_subst,← mk_one_pow_eq_mk_choose_add]
    rw [subst_pow hd]
  rw [he,coeff_subst' hd, finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_mk,smul_eq_mul,disp,mul_pow,coeff_X_pow_mul',
      ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),shift_coeff]
  · intro m hm
    by_contra e
    have hlt : n < m := by
      simp only [Finset.mem_coe,Finset.mem_range] at e
      omega
    apply hm
    dsimp only
    rw [disp,mul_pow,coeff_X_pow_mul',ite_eq_right hlt.not_ge, smul_zero]

theorem phase_support (r : A) (i : Fin 3) : OnAxis i (phase r i) := by
  intro j hj
  exact (Avoid.single (d := step (i,true)) (by simp [step,hj.symm])).add
    (Avoid.single (d := -step (i,true)) (by simp [step,hj.symm]))

theorem inverse_support (r D : A) (i : Fin 3) (k n : ℕ) :
    OnAxis i (coeff n (inverse r D i ^ (k+1))) := by
  intro j hj
  rw [inverse_coeff]
  exact Avoid.sum fun _ _ =>
    (Avoid.nat _).mul (((Avoid.scalar _).pow _).mul (((phase_support r i j hj).pow _).mul
      (Avoid.nat _)))

theorem phase_zero (r : A) (i : Fin 3) (n : ℕ) :
    (phase r i ^ n).coeff 0 = if 2 ∣ n then r^n * (n.choose (n/2) : A) else 0 := by
  rw [phase,add_pow,AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  have hiff (m : ℕ) : m • step (i,true) + (n-m) • (-step (i,true)) = 0 ↔ 2*m = n := by
    constructor
    · intro h
      have e := congrFun h i
      simp [step] at e
      omega
    · intro h
      rw [show n-m = m by omega, smul_neg,add_neg_cancel]
  rw [Finset.sum_eq_single (n/2)]
  · rw [AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.coeff_mul_natCast,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,← pow_add,Nat.add_sub_of_le (Nat.div_le_self n 2)]
    split_ifs with h h' h'
    · rfl
    · rw [hiff] at h
      omega
    · rw [hiff] at h
      omega
    · rw [zero_mul]
  · intro m _ h
    rw [AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.coeff_mul_natCast,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right (by rw [hiff];omega),zero_mul]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n 2)))).elim

end Turns.Reversal.Straight.Boundary
