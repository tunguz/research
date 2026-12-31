import Turns.ReversalStraightMarkWindow

/-! # Uniform active truncation of the complete determinant and logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection.Window
open Finset Tensor
open scoped LaurentPolynomial

variable {A : Type*} [Field A] {k t u : ℕ} (n : ℕ) (i j : Fin 3)

private theorem u_low (i : Fin 3) (u : ℕ) :
    ProjectionMoments.Bounded ((datum A k u).u i) 0 := by
  change ProjectionMoments.Bounded (∑ j ∈ range u, (ProjectionMoments.V i)^j) 0
  induction u with
  | zero => simp [ProjectionMoments.Bounded]
  | succ u ih =>
    rw [sum_range_succ]
    exact ih.add (by simpa using (ProjectionMoments.vc (R:=A[T;T⁻¹]) i).pow u)

private theorem u_close (hu : t ≤ u) (hi : i.val < k) :
    Close k t 0 (C ((datum A k u).u i)) (C ((datum A k t).u i)) :=
  Close.single 0 (u_low i _) (u_low i _) (high_tail i hi u hu)

private theorem v_close :
    Close k t 0 (C ((datum A k u).v i)) (C ((datum A k t).v i)) := by
  apply Close.eq
  have hv : ProjectionMoments.Bounded (-(ProjectionMoments.V i) : Coeff A) 0 :=
    fun e he => ProjectionMoments.vc i e (by simpa using he)
  change Low 0 (C (1-ProjectionMoments.V i : Coeff A))
  rw [sub_eq_add_neg]
  exact Low.C (ProjectionMoments.bounded_one.add hv)

private theorem z_close :
    Close k t 1 (C ((datum A k u).z i)) (C ((datum A k t).z i)) :=
  Close.eq (Low.C (ProjectionMoments.wc i))

private theorem base (x : A[T;T⁻¹]) :
    Close k t 0 (C (ProjectionMoments.const x)) (C (ProjectionMoments.const x)) :=
  Close.eq (Low.C (ProjectionMoments.cc x))

private theorem prm (j : Fin 6) : Close k t 0 (param j : Rep (Coeff A)) (param j) :=
  Close.basic _

private theorem rail (i : Fin 3) (a : ℤ) :
    Close k t 0 (Mark.axis i a : Rep (Coeff A)) (Mark.axis i a) :=
  Close.basic _

private theorem four : Close k t 0 (4 : Rep (Coeff A)) 4 := by
  simpa using (Close.natCast (k:=k) (t:=t) (K:=A) 4)

private theorem eight : Close k t 0 (8 : Rep (Coeff A)) 8 := by
  simpa using (Close.natCast (k:=k) (t:=t) (K:=A) 8)

private theorem Xc : Close k t 0 (C ((datum A k u).x)) (C ((datum A k t).x)) :=
  base _

private theorem Tc : Close k t 0 (C ((datum A k u).t)) (C ((datum A k t).t)) :=
  base _

private theorem hc : Close k t 0 (C ((datum A k u).half)) (C ((datum A k t).half)) :=
  base _

private theorem ac :
    Close k t 0 (datum A k u).state.a (datum A k t).state.a :=
  ((prm 5).pow0 2).mul (Tc (u:=u))

private theorem tc :
    Close k t 0 (datum A k u).state.T (datum A k t).state.T :=
  (prm 5).mul (Tc (u:=u))

private theorem Ec :
    Close k t 0 (datum A k u).state.E (datum A k t).state.E :=
  (prm 5).mul (prm 1)

private theorem ec :
    Close k t 0 (datum A k u).state.e (datum A k t).state.e :=
  (prm 1).mul (Xc (u:=u))

private theorem pc :
    Close k t 0 (datum A k u).state.p (datum A k t).state.p :=
  ((prm 5).mul ((prm 0).sub (eight.mul (Ec (u:=u))))).mul (hc (u:=u))

private theorem lc :
    Close k t 0 (datum A k u).state.ℓ (datum A k t).state.ℓ :=
  ((prm 5).mul (((prm 2).sub (Close.two.mul (prm 3))).add (four.mul (Ec (u:=u))))).sub
    (Close.two.mul (prm 4))

private theorem wave :
    Close k t 0 ((datum A k u).W i) ((datum A k t).W i) :=
  (Close.one.add (Xc (u:=u))).sub (rail i 1)

private theorem wc :
    Close k t 0 ((datum A k u).site n i).w ((datum A k t).site n i).w := by
  change Close k t 0 (if decide (i.val < k) then _ else _)
    (if decide (i.val < k) then _ else _)
  split
  · exact (v_close i).add (ac (u:=u))
  · exact (tc (u:=u)).mul ((wave (u:=u)) i)

private theorem zc :
    Close k t 1 ((datum A k u).site n i).z ((datum A k t).site n i).z := by
  change Close k t 1 (if decide (i.val < k) then _ else _)
    (if decide (i.val < k) then _ else _)
  split
  · exact z_close i
  · exact ((((tc (u:=u)).mul ((wave (u:=u)) i)).sub (ac (u:=u))).geo n).weaken (by decide)

private theorem ph :
    Close k t 1 (phase ((datum A k u).site n i)) (phase ((datum A k t).site n i)) :=
  ((((wc (u:=u)) n i).sub Close.two).pow0 2).mul ((zc (u:=u)) n i)

private theorem normal (hu : t ≤ u) :
    Close k t 0 ((datum A k u).normal n i) ((datum A k t).normal n i) := by
  unfold Data.normal
  change Close k t 0 (if decide (i.val < k) then _ else _)
    (if decide (i.val < k) then _ else _)
  split
  · rename_i hi
    exact (((((tc (u:=u)).add (prm 5)).sub (ac (u:=u))).mul (u_close i hu (of_decide_eq_true hi))).geo n)
  · exact rail i (-1)

private theorem tau_close : Close k t 0 (tau : Rep (Coeff A)) tau := Close.basic _

private theorem Kc :
    Close k t 1 ((datum A k u).excessK n i) ((datum A k t).excessK n i) :=
  ((((tau_close.pow0 2).sub ((Close.two.mul (Close.one.add (Xc (u:=u)))).mul (rail i 1))).add
    ((rail i 1).pow0 2)).mul (Tc (u:=u))).mul ((zc (u:=u)) n i)

private theorem pe :
    Close k t 0 ((datum A k u).state.p+2*(datum A k u).state.ρ*(datum A k u).state.E)
      ((datum A k t).state.p+2*(datum A k t).state.ρ*(datum A k t).state.E) :=
  (pc (u:=u)).add ((Close.two.mul (prm 5)).mul (Ec (u:=u)))

private theorem qe :
    Close k t 0 ((datum A k u).state.q-(datum A k u).state.ρ*(datum A k u).state.E)
      ((datum A k t).state.q-(datum A k t).state.ρ*(datum A k t).state.E) :=
  (prm 4).sub ((prm 5).mul (Ec (u:=u)))

private theorem Hc (hu : t ≤ u) :
    Close k t 1 ((datum A k u).hTerm n i) ((datum A k t).hTerm n i) := by
  unfold Data.hTerm
  apply Close.mu (a:=1) _ (normal n i hu) (le_refl (1:ℕ))
  by_cases hi : i.val < k
  · have ha (s : ℕ) : (datum A k s).active i = true := decide_eq_true hi
    have hb (s : ℕ) : ((datum A k s).site n i).active = true := ha s
    rw [ite_eq_left (ha _),ite_eq_left (ha _),H,H,ite_eq_left (hb _),ite_eq_left (hb _)]
    exact ((((((tc (u:=u)).neg.add ((wc (u:=u)) n i)).sub (prm 5)).weaken (by decide : 0 ≤ 1)).sub
      ((pe (u:=u)).mul ((ph (u:=u)) n i))).add ((Close.two.mul (pc (u:=u))).weaken (by decide))).mul (u_close i hu hi)
  · have ha (s : ℕ) : ¬(datum A k s).active i = true := by simpa [datum] using hi
    rw [ite_eq_right (ha _),ite_eq_right (ha _)]
    exact (((rail i 1).add ((prm 0).mul (Xc (u:=u)))).weaken (by decide : 0 ≤ 1)).add
      (((prm 5).mul (pe (u:=u))).mul ((Kc (u:=u)) n i))

private theorem Uc (hu : t ≤ u) :
    Close k t 1 ((datum A k u).uTerm n i) ((datum A k t).uTerm n i) := by
  unfold Data.uTerm
  apply Close.mu (a:=1) _ (normal n i hu) (le_refl (1:ℕ))
  by_cases hi : i.val < k
  · have ha (s : ℕ) : (datum A k s).active i = true := decide_eq_true hi
    have hb (s : ℕ) : ((datum A k s).site n i).active = true := ha s
    rw [ite_eq_left (ha _),ite_eq_left (ha _),Tensor.U,Tensor.U,ite_eq_left (hb _),ite_eq_left (hb _)]
    exact ((((((prm 3).mul ((wc (u:=u)) n i)).add (lc (u:=u))).weaken (by decide : 0 ≤ 1)).add
      ((qe (u:=u)).mul ((ph (u:=u)) n i))).sub ((Close.two.mul (prm 4)).weaken (by decide))).neg.mul
      (u_close i hu hi)
  · have ha (s : ℕ) : ¬(datum A k s).active i = true := by simpa [datum] using hi
    rw [ite_eq_right (ha _),ite_eq_right (ha _)]
    exact ((((prm 3).mul (tau_close.sub (rail i 1))).add ((prm 2).mul (Xc (u:=u)))).weaken
      (by decide : 0 ≤ 1)).add (((prm 5).mul (qe (u:=u))).mul ((Kc (u:=u)) n i))

private theorem Pairc (hu : t ≤ u) :
    Close k t 2 ((datum A k u).pairTerm n i j) ((datum A k t).pairTerm n i j) := by
  unfold Data.pairTerm
  apply Close.mu (a:=2) _ (normal n j hu) (le_refl (2:ℕ))
  apply Close.mu (a:=2) _ (normal n i hu) (le_refl (2:ℕ))
  unfold cross
  apply Close.mu (b:=0) ((((Close.one.sub (ac (u:=u))).pow0 2).mul ((zc (u:=u)) n i)).mul ((zc (u:=u)) n j)) _ (le_refl (2:ℕ))
  have hab (a : Fin 3) (s : ℕ) : ((datum A k s).site n a).active = decide (a.val < k) := rfl
  simp only [hab,decide_eq_true_eq]
  have hw := ((wc (u:=u) (t:=t) (A:=A) (k:=k) n i).sub ((wc (u:=u)) n j)).pow0 2
  split_ifs with hi hj hj
  · exact ((((Ec (u:=u)).mul hw).mul (u_close i hu hi)).mul (u_close j hu hj)).neg
  · exact ((ec (u:=u)).mul hw).mul (u_close i hu hi)
  · exact ((ec (u:=u)).mul hw).mul (u_close j hu hj)
  · exact ((Ec (u:=u)).mul ((((wave (u:=u)) i).sub ((wave (u:=u)) j)).pow0 2)).neg

theorem determinant_close (hu : t ≤ u) :
    Close k t 3 ((datum A k u).determinant n) ((datum A k t).determinant n) := by
  have h := fun i => Hc (A:=A) (k:=k) n i hu
  have f := fun i => Uc (A:=A) (k:=k) n i hu
  have p := fun i j => Pairc (A:=A) (k:=k) n i j hu
  exact (((((((((h 0).mul (h 1)).mul (h 2)).sub (((h 0).mul (f 1)).mul (f 2))).sub
    (((h 1).mul (f 2)).mul (f 0))).sub (((h 2).mul (f 0)).mul (f 1))).sub
    (((Close.two.mul (f 0)).mul (f 1)).mul (f 2))).add
    ((p 0 1).mul ((h 2).add (f 2)))).add ((p 1 2).mul ((h 0).add (f 0)))).add
    ((p 2 0).mul ((h 1).add (f 1)))

theorem determinant_low (A : Type*) [Field A] (k n t : ℕ) :
    Low 3 ((datum A k t).determinant n) :=
  (determinant_close n (le_refl t)).left

end Turns.Reversal.Straight.Mark.Projection.Window

namespace Turns.Reversal.Straight.Mark.Projection
open Finset

theorem row_stable (A : Type*) [Field A] {n t u : ℕ} (ht : 3*n ≤ t) (hu : 3*n ≤ u) :
    row A n t = row A n u := by
  have h (s : ℕ) (hs : 3*n ≤ s) : row A n s = row A n (3*n) := by
    unfold row
    refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
    exact ((Window.determinant_close n hs).logSum n).lift_eq le_rfl r
  exact (h t ht).trans (h u hu).symm

end Turns.Reversal.Straight.Mark.Projection

