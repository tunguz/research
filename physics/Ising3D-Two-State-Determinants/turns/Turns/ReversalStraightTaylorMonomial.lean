import Turns.ReversalStraightTaylorCanon
import Turns.ReversalStraightTaylorEmbed

/-! # The exponent and phase of each embedded window monomial -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments
open scoped LaurentPolynomial
variable {K : Type*} [CommRing K]

private def atom (K : Type*) [CommRing K] (u : Index) (a : K) : Phases (EmbedA K) :=
  AddMonoidAlgebra.single (phaseIndex u)
    (C (X^(u 6) * C (MvPolynomial.monomial (paramIndex u) a)))

private theorem param_add (u v : Index) :
    paramIndex (u+v) = paramIndex u + paramIndex v := by
  ext i
  fin_cases i <;> simp [paramIndex]

private theorem phase_add (u v : Index) :
    phaseIndex (u+v) = phaseIndex u + phaseIndex v := by
  simp only [phaseIndex,Finsupp.add_apply,Nat.cast_add,Prod.mk_add_mk]
  apply Prod.ext
  · dsimp; omega
  · apply Prod.ext <;> dsimp <;> omega

private theorem amount_add (u v : Index) : amount (u+v) = amount u + amount v := by
  simp only [amount,Finsupp.add_apply]
  omega

private theorem atom_mul (u v : Index) (a b : K) :
    atom K (u+v) (a*b) = atom K u a * atom K v b := by
  rw [atom,atom,atom,param_add,phase_add,Finsupp.add_apply,pow_add,
    ← MvPolynomial.monomial_mul_monomial,AddMonoidAlgebra.single_mul_single]
  simp only [map_mul]
  exact congrArg (AddMonoidAlgebra.single _) (mul_mul_mul_comm _ _ _ _)

private theorem param_zero : paramIndex 0 = 0 := by
  ext i
  fin_cases i <;> simp [paramIndex]

private theorem atom_zero (a : K) :
    C (atom K 0 a) = embedBase K a := by
  have he : phaseIndex 0 = 0 := by simp [phaseIndex]
  rw [atom,param_zero,he,Finsupp.zero_apply,pow_zero,one_mul]
  rfl

private def mark (K : Type*) [CommRing K] (u : Index) : Embed K :=
  C (C (atom K u 1) * X ^ amount u)

private theorem mark_mul (K : Type*) [CommRing K] (u v : Index) :
    mark K (u+v) = mark K u * mark K v := by
  have h := atom_mul u v (1:K) 1
  rw [one_mul] at h
  rw [mark,mark,mark,amount_add,pow_add,h]
  simp only [map_mul]
  ring

private theorem mark_zero (K : Type*) [CommRing K] : mark K 0 = 1 := by
  simp [mark,atom_zero,amount]

set_option maxHeartbeats 600000 in
private theorem param_single (i : Fin 16) :
    paramIndex (Finsupp.single i 1) =
      if h : i.val < 5 then Finsupp.single (⟨i.val,by omega⟩:Fin 6) 1 else 0 := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [paramIndex]

private theorem mon_single (j : Fin 6) :
    MvPolynomial.monomial (Finsupp.single j 1) (1:K) = MvPolynomial.X j := rfl

private theorem mon_zero : MvPolynomial.monomial (0 : Fin 6 →₀ ℕ) (1:K) = 1 := rfl

set_option maxHeartbeats 1000000 in
private theorem mark_single (K : Type*) [CommRing K] (i : Fin 16) :
    mark K (Finsupp.single i 1) = embedVars K i := by
  rw [mark,atom,param_single]
  fin_cases i <;> norm_num only [Fin.isValue,Fin.reduceFinMk,Fin.val_natCast,
    Fin.reduceLT,↓reduceDIte,mon_single,mon_zero,phaseIndex,amount,vi,zi,
    Finsupp.single_apply,Fin.reduceEq,↓reduceIte,Int.cast_natCast,Int.natCast_zero,
    Int.natCast_one,Nat.zero_add,Nat.add_zero,pow_zero,pow_one,map_one,one_mul,mul_one,
    zero_sub,sub_zero,map_mul] <;> try rfl
  change C (C (1:Phases (EmbedA K))) * C X = C X
  rw [map_one,map_one,one_mul]


private theorem embed_powers (K : Type*) [CommRing K] (u : Index) :
    embedJet K (MvPolynomial.monomial u 1) = mark K u := by
  let P (v : Index) := embedJet K (MvPolynomial.monomial v 1) = mark K v
  have hz : P 0 := by
    unfold P
    rw [mark_zero]; exact map_one _
  have ha (a b : Index) (h : P a) (g : P b) : P (a+b) := by
    unfold P at *
    rw [mark_mul,← h,← g,← map_mul,MvPolynomial.monomial_mul_monomial,one_mul]
  refine Finsupp.induction_linear (motive:=P) u hz ha ?_
  intro i n
  induction n with
  | zero => rw [Finsupp.single_zero]; exact hz
  | succ n hn =>
    rw [Finsupp.single_add]
    apply ha _ _ hn
    unfold P
    rw [mark_single]
    exact embedJet_X K i

/-- The first three W markers map to one. Thus no support assumption
is needed on the incoming index. -/
theorem embed_monomial (K : Type*) [CommRing K] (u : Index) (a : K[T;T⁻¹]) (y ν : ℕ) :
    coeff ν (coeff y (embedJet K (MvPolynomial.monomial u a))) =
      if ν = amount u then
        AddMonoidAlgebra.single (phaseIndex u)
          (C (X^(u 6) * C (MvPolynomial.monomial (paramIndex u)
            (coeff y (Decay.expand a)))))
      else 0 := by
  have hc : MvPolynomial.monomial u a = MvPolynomial.C a * MvPolynomial.monomial u 1 := by
    rw [MvPolynomial.C_mul_monomial,mul_one]
  rw [hc,map_mul,embedJet_C,embed_powers,mark,coeff_mul_C,coeff_map,← atom_zero,
    ← mul_assoc,← map_mul,← atom_mul,zero_add,mul_one,coeff_C_mul_X_pow]
  rfl

end Turns.Reversal.Straight.Infinity.Jet
