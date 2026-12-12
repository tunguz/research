namespace Reduction

open OrbitFlow

private theorem flux_continuous {G A P S Q R : ℝ → ℝ} {k : ℝ}
    (cg : ContinuousOn G (Icc (-1) 1)) (ca : ContinuousOn A (Icc (-1) 1))
    (cp : ContinuousOn P (Icc (-1) 1)) (cs : ContinuousOn S (Icc (-1) 1))
    (cq : ContinuousOn Q (Icc (-1) 1)) (cr : ContinuousOn R (Icc (-1) 1))
    (pg : ∀ x ∈ Icc (-1) 1, 0 < G x)
    (pp : ∀ x ∈ Icc (-1) 1, 0 < P x) :
    ContinuousOn (fun x => Q x * energy (-1) 1 k (G x) (P x) (Q x) (R x)
      (A x / G x) (S x / (G x * P x))) (Icc (-1) 1) := by
  have g0 := fun x hx => (pg x hx).ne'
  have cu := ca.div cg g0
  have cv := cs.div (cg.mul cp) (fun x hx => mul_ne_zero (g0 x hx) (pp x hx).ne')
  have ck : ContinuousOn (fun x => k^2/(G x * P x^2)) (Icc (-1) 1) :=
    continuousOn_const.div (cg.mul (cp.pow 2))
      (fun x hx => mul_ne_zero (g0 x hx) (pow_ne_zero 2 (pp x hx).ne'))
  have c₀ := cp.div cg g0
  exact cq.mul ((((cr.mul ((continuousOn_const.mul cu).add cv)).sub
    (cq.mul (((cu.pow 2).add (cu.mul cv)).add (cv.pow 2)))).sub
    (continuousOn_const.mul ((c₀.sub continuousOn_const).sub (continuousOn_const.mul cg)))).sub
    ((ck.sub c₀).sub (continuousOn_const.mul cg)))

/-- Recover both logarithmic slopes and all first-order flow hypotheses
from the differentiated scalar reconstruction and the angular constant. -/
theorem toFlow {G A B Q R W P S om : ℝ → ℝ} {k : ℝ}
    (h : Jet G A B Q R W)
    (ep : ∀ x, P x = pVal (G x) (A x) (B x) (Q x) (R x))
    (es : ∀ x, S x = sVal (G x) (A x) (B x) (Q x) (R x) (W x))
    (cp : ContinuousOn P (Icc (-1) 1)) (cs : ContinuousOn S (Icc (-1) 1))
    (pp : ∀ x ∈ Icc (-1) 1, 0 < P x)
    (ek : ∀ x ∈ Ioo (-1) 1, k^2 = kVal (G x) (A x) (B x) (Q x) (R x) (P x) (S x))
    (ho : ∀ x ∈ Ioo (-1) 1, HasDerivAt om (k/(G x * P x ^ 2)) x) :
    InteriorFlow (-1) 1 k (-1) 1 G P Q R (fun x => A x/G x) (fun x => S x/(G x*P x)) om := by
  have g0 := fun x (hx : x ∈ Ioo (-1 : ℝ) 1) => (h.pg x (Ioo_subset_Icc_self hx)).ne'
  have p0 := fun x (hx : x ∈ Ioo (-1 : ℝ) 1) => (pp x (Ioo_subset_Icc_self hx)).ne'
  have ep' : P = Jet.P G A B Q R := funext ep
  have es' : S = Jet.S G A B Q R W := funext es
  have dp (x : ℝ) (hx : x ∈ Ioo (-1) 1) : HasDerivAt P (S x/G x) x := by
    rw [ep', es']
    exact h.dp hx
  have ds (x : ℝ) (hx : x ∈ Ioo (-1) 1) :
      HasDerivAt S (sRate (G x) (A x) (B x) (P x)) x := by
    rw [ep', es']
    exact h.ds hx
  refine ⟨fun x hx => h.pg x (Ioo_subset_Icc_self hx),
    fun x hx => pp x (Ioo_subset_Icc_self hx), h.pq, h.left,
    flux_continuous h.cg.continuousOn h.ca.continuousOn cp cs h.cq.continuousOn
      h.cr.continuousOn h.pg pp, ?_, ?_, h.dq, ?_, ?_, ?_, ho⟩
  · intro x hx
    refine (h.dg x hx).congr_deriv ?_
    field_simp [g0 x hx]
  · intro x hx
    refine (dp x hx).congr_deriv ?_
    field_simp [g0 x hx, p0 x hx]
  · intro x hx
    refine (h.dr x hx).congr_deriv ?_
    ring
  · intro x hx
    refine ((h.da x hx).div (h.dg x hx) (g0 x hx)).congr_deriv ?_
    rw [ep x]
    unfold U pVal
    field_simp [g0 x hx, (h.pq x hx).ne']
    ring
  · intro x hx
    refine ((ds x hx).div ((h.dg x hx).mul (dp x hx))
      (mul_ne_zero (g0 x hx) (p0 x hx))).congr_deriv ?_
    unfold V
    rw [ek x hx]
    simp only [kVal, sRate, Pi.mul_apply]
    field_simp [g0 x hx, p0 x hx, (h.pq x hx).ne']
    ring

#print axioms toFlow
end Reduction
