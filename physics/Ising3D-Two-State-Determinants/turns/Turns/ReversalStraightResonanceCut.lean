import Turns.ReversalStraightResonanceFrozen

/-! # Coefficient specialization and absent active denominators -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open scoped Polynomial
open Finset
variable {K : Type*} [CommRing K]

def omitShifts (t : Deg) := t.1 0 = 0 ∧ t.1 1 = 0

theorem omitShifts_add (u v : Deg) : omitShifts (u+v) ↔ omitShifts u ∧ omitShifts v := by
  simp only [omitShifts,Prod.fst_add,Pi.add_apply]
  omega

open scoped Classical in
def cutPowers (K : Type*) [CommRing K] : Multiplicative Deg →* Rep K where
  toFun t := if omitShifts t.toAdd then AddMonoidAlgebra.single t.toAdd 1 else 0
  map_one' := by
    change (if omitShifts 0 then AddMonoidAlgebra.single 0 1 else 0) = (1 : Rep K)
    rw [ite_eq_left (by simp [omitShifts] : omitShifts 0)]
    rfl
  map_mul' a b := by
    simp only [show (a*b).toAdd = a.toAdd + b.toAdd from rfl,omitShifts_add]
    split_ifs <;> simp_all [AddMonoidAlgebra.single_mul_single]

def cut : Rep K →+* Rep K :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom) (cutPowers K)
    (fun _ _ => Commute.all _ _)

open scoped Classical in
theorem cut_single (d : Deg) (a : K) :
    cut (AddMonoidAlgebra.single d a) =
      if omitShifts d then AddMonoidAlgebra.single d a else 0 := by
  rw [cut,AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single 0 a * (if omitShifts d then AddMonoidAlgebra.single d 1 else 0) = _
  split <;> simp [AddMonoidAlgebra.single_mul_single]

theorem cut_coeff (F : Rep K) {t : Deg} (ht : omitShifts t) :
    (cut F).coeff t = F.coeff t := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single d x =>
    rw [cut_single]
    split
    · rfl
    · have htd : t ≠ d := by rintro rfl; contradiction
      simp [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne htd]

theorem cut_const (x : K) : cut (C x) = C x := by
  classical
  simp [C,cut_single,omitShifts]

theorem cut_axis (i : Fin 3) (a : ℤ) : cut (axis i a : Rep K) = axis i a := by
  classical
  simp [axis,cut_single,omitShifts]

theorem cut_tau : cut (tau : Rep K) = tau := by
  classical
  simp [tau,cut_single,omitShifts]

theorem cut_param (i : Fin 6) :
    cut (param i : Rep K) = if i = 0 ∨ i = 1 then 0 else param i := by
  classical
  fin_cases i <;> simp [param,cut_single,omitShifts]

theorem cut_log (N : ℕ) (s : ℕ → K) (F : Rep K) :
    cut (logSum N s F) = logSum N s (cut F) := by
  simp only [logSum,map_sum,map_mul,cut_const,map_pow,map_sub,map_one]

/-- No straight-factor variable from an active axis occurs in the
Laurent expansion. This is used after each power is taken. -/
def Flat (i : Fin 3) (F : Rep K) : Prop :=
  ∀ t : Deg, F.coeff t ≠ 0 → t.2.2 i = 0

namespace Flat
variable {i : Fin 3} {F G : Rep K}

theorem add (hf : Flat i F) (hg : Flat i G) : Flat i (F+G) :=
  fun t ht => (add_split ht).elim (hf t) (hg t)

theorem neg (hf : Flat i F) : Flat i (-F) :=
  fun t ht => hf t (by simpa using ht)

theorem sub (hf : Flat i F) (hg : Flat i G) : Flat i (F-G) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem mul (hf : Flat i F) (hg : Flat i G) : Flat i (F*G) := by
  intro t ht
  obtain ⟨a,b,ha,hb,rfl⟩ := mul_split ht
  simp [hf a ha,hg b hb]

theorem single (t : Deg) (x : K) (h : t.2.2 i = 0) :
    Flat i (AddMonoidAlgebra.single t x) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_single] at hu
  have he : u = t := mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hu))
  rw [he,h]

theorem zero : Flat i (0 : Rep K) := by simp [Flat]
theorem one : Flat i (1 : Rep K) := single 0 1 rfl
theorem two : Flat i (2 : Rep K) := by rw [← one_add_one_eq_two]; exact one.add one
theorem scalar (x : K) : Flat i (C x) := single 0 x rfl
theorem prm (a : Fin 6) : Flat i (param a : Rep K) := single _ 1 rfl
theorem time : Flat i (tau : Rep K) := single _ 1 rfl

theorem pow (hf : Flat i F) (n : ℕ) : Flat i (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem log (hf : Flat i F) (N : ℕ) (s : ℕ → K) : Flat i (logSum N s F) := by
  induction N with
  | zero => rw [logSum,range_zero,sum_empty]; exact zero
  | succ n ih =>
    rw [logSum,sum_range_succ]
    exact ih.add ((scalar _).mul ((hf.sub one).pow n))

theorem ray {l : Fin 3} {p : Option K} (h : i = l → p ≠ none) : Flat i (pole l p) := by
  cases p with
  | none =>
    have hi : i ≠ l := fun hh => h hh rfl
    exact single _ 1 (Pi.single_eq_of_ne hi _)
  | some => exact zero

theorem tri {h k l u v w a b c : Rep K}
    (hh : Flat i h) (hk : Flat i k) (hl : Flat i l)
    (hu : Flat i u) (hv : Flat i v) (hw : Flat i w)
    (ha : Flat i a) (hb : Flat i b) (hc : Flat i c) :
    Flat i (Tensor.tri h k l u v w a b c) := by
  have X := ((hh.mul hk).mul hl).sub ((hh.mul hv).mul hw)
  have Y := (X.sub ((hk.mul hw).mul hu)).sub ((hl.mul hu).mul hv)
  have Z := Y.sub (((two.mul hu).mul hv).mul hw)
  exact ((Z.add (ha.mul (hl.add hw))).add (hb.mul (hh.add hu))).add (hc.mul (hk.add hv))

theorem body (x : K) {p q r : Option K} (hp : i = 0 → p ≠ none)
    (hq : i = 1 → q ≠ none) (hr : i = 2 → r ≠ none) :
    Flat i (frozen x p q r) := by
  have A := ray hp
  have B := ray hq
  have D := ray hr
  have H := (prm 0).mul (scalar (i:=i) x)
  have U := ((prm 3).mul time).add ((prm 2).mul (scalar (i:=i) x))
  have E := (prm 1).mul (scalar (i:=i) x)
  exact tri (one.add (H.mul A)) (one.add (H.mul B)) (one.add (H.mul D))
    (((U.mul A).sub (prm 3)).sub ((prm 4).mul (scalar _)))
    (((U.mul B).sub (prm 3)).sub ((prm 4).mul (scalar _)))
    (((U.mul D).sub (prm 3)).sub ((prm 4).mul (scalar _)))
    (E.mul ((A.mul (scalar _)).add (B.mul (scalar _))))
    (E.mul ((B.mul (scalar _)).add (D.mul (scalar _))))
    (E.mul ((D.mul (scalar _)).add (A.mul (scalar _))))

theorem vanish (hf : Flat i F) {t : Deg} (h : t.2.2 i < 0) : F.coeff t = 0 :=
  by_contra fun hn => h.ne (hf t hn)

end Flat
end Turns.Reversal.Straight.Mark.Frozen
