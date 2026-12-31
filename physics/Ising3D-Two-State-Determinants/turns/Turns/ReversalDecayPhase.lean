import Turns.ReversalDecayDifferential

/-! # Laurent phase derivatives preserving the coefficient subring -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Diff
open PowerSeries

variable {R : Type*} [CommRing R] {S : Subring R}

def action (d : Exponents → R →+ R) : Phases R →+ Phases R where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support
    (fun e => d e (f.coeff e)) (fun e he => Finsupp.mem_support_iff.mpr
      (fun h => he (by rw [h,map_zero]))))
  map_zero' := by
    ext e
    change d e ((0 : Phases R).coeff e) = _
    simp
  map_add' f g := by
    ext e
    change d e ((f+g).coeff e) = _
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,map_add]
    rfl

theorem coeff_action (d : Exponents → R →+ R) (f : Phases R) (e : Exponents) :
    (action d f).coeff e = d e (f.coeff e) := rfl

theorem action_single (d : Exponents → R →+ R) (e : Exponents) (a : R) :
    action d (AddMonoidAlgebra.single e a) = AddMonoidAlgebra.single e (d e a) := by
  ext u
  rw [coeff_action,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,Finsupp.single_apply]
  split
  · subst u; rfl
  · exact map_zero _

def byPhase (d : Exponents → R →+ R)
    (hd : ∀ e f a b, d (e+f) (a*b) = d e a * b + a * d f b)
    (hs : ∀ e, ∀ a ∈ S, d e a ∈ S) : Diff (phRing S) where
  d := action d
  mem f hf := mem_phRing.mpr fun e => hs e _ (mem_phRing.mp hf e)
  rule f g := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih ih' => rw [add_mul,map_add,ih,ih',map_add,add_mul,add_mul]; abel
    | single e a =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ih ih' => rw [mul_add,map_add,ih,ih',map_add,mul_add,mul_add]; abel
      | single f b =>
        rw [AddMonoidAlgebra.single_mul_single,action_single,action_single,action_single,
          AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,hd,
          AddMonoidAlgebra.single_add]

def ph (D : Diff S) : Diff (phRing S) :=
  byPhase (fun _ => D.d) (fun _ _ => D.rule) (fun _ => D.mem)

theorem coeff_ph (D : Diff S) (f : Phases R) (e : Exponents) :
    (D.ph.d f).coeff e = D.d (f.coeff e) := rfl

def index (S : Subring R) (w : Exponents →+ ℤ) : Diff (phRing S) :=
  byPhase (fun e => AddMonoidHom.mulLeft ((w e : ℤ) : R))
    (by
      intro e f a b
      change (↑(w (e+f)) : R) * (a*b) = ↑(w e) * a * b + a * (↑(w f)*b)
      rw [map_add,Int.cast_add]
      ring)
    (fun e _ h => S.mul_mem (intCast_mem S _) h)

theorem coeff_index (S : Subring R) (w : Exponents →+ ℤ) (f : Phases R) (e : Exponents) :
    ((index S w).d f).coeff e = (w e : R) * f.coeff e := rfl

end Turns.Reversal.ProjectionMoments.Pole.Diff
