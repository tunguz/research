/- Scalar reduction at Λ = -1 and c = 1. A, B, R and W represent G', G'',
Q' and G'''/G using smooth extensions from the interior. -/
namespace Reduction

def pVal (g a b q r : ℝ) := 2*g*(1-g)+r*a+q*(b-a^2/g)
def sVal (g a b q r w : ℝ) := 2*g^2*a+2*r*b*g-r*a^2+q*(g^2*w-2*a*b+a^3/g)
def sRate (g a b p : ℝ) := (a^2/g-2*b)*p
def kVal (g a b q r p s : ℝ) :=
  p*r*s+q*(p*sRate g a b p-p*a*s/g-s^2/g)-2*g^2*p^2+p^3

section Differential
variable {G A B Q R W P S : ℝ → ℝ} {x : ℝ}
private lemma slope {f : ℝ → ℝ} {u v : ℝ} (h : HasDerivAt f u x) (e : u = v) :
    HasDerivAt f v x := e ▸ h

theorem p_deriv (g0 : G x ≠ 0)
    (hg : HasDerivAt G (A x) x) (ha : HasDerivAt A (B x) x)
    (hb : HasDerivAt B (G x*W x) x) (hq : HasDerivAt Q (R x) x)
    (hr : HasDerivAt R (-2+6*G x) x) :
    HasDerivAt (fun y => pVal (G y) (A y) (B y) (Q y) (R y))
      (sVal (G x) (A x) (B x) (Q x) (R x) (W x)/G x) x := by
  refine slope ((((hg.const_mul 2).mul (hg.const_sub 1)).add (hr.mul ha)).add
    (hq.mul (hb.sub ((ha.pow 2).div hg g0)))) ?_
  simp only [sVal, Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem s_deriv (g0 : G x ≠ 0) (q0 : Q x ≠ 0)
    (hg : HasDerivAt G (A x) x) (ha : HasDerivAt A (B x) x)
    (hb : HasDerivAt B (G x*W x) x) (hq : HasDerivAt Q (R x) x)
    (hr : HasDerivAt R (-2+6*G x) x)
    (hw : HasDerivAt W ((-3*R x*W x-10*B x)/Q x) x) :
    HasDerivAt (fun y => sVal (G y) (A y) (B y) (Q y) (R y) (W y))
      (sRate (G x) (A x) (B x) (pVal (G x) (A x) (B x) (Q x) (R x))) x := by
  have h₁ := ((((hg.pow 2).const_mul 2).mul ha).add
    (((hr.const_mul 2).mul hb).mul hg)).sub (hr.mul (ha.pow 2))
  have h₂ := (((hg.pow 2).mul hw).sub ((ha.const_mul 2).mul hb)).add ((ha.pow 3).div hg g0)
  refine slope (h₁.add (hq.mul h₂)) ?_
  simp only [pVal, sRate, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem k_deriv (g0 : G x ≠ 0)
    (hg : HasDerivAt G (A x) x) (ha : HasDerivAt A (B x) x)
    (hb : HasDerivAt B (G x*W x) x) (hq : HasDerivAt Q (R x) x)
    (hr : HasDerivAt R (-2+6*G x) x)
    (hp : HasDerivAt P (S x / G x) x)
    (hs : HasDerivAt S (sRate (G x) (A x) (B x) (P x)) x)
    (ep : P x = pVal (G x) (A x) (B x) (Q x) (R x))
    (es : S x = sVal (G x) (A x) (B x) (Q x) (R x) (W x)) :
    HasDerivAt (fun y => kVal (G y) (A y) (B y) (Q y) (R y) (P y) (S y)) 0 x := by
  have h₁ := ((((ha.pow 2).div hg g0).sub (hb.const_mul 2)).mul hp)
  have h₂ := ((hp.mul h₁).sub (((hp.mul ha).mul hs).div hg g0)).sub ((hs.pow 2).div hg g0)
  have h₃ := (((hp.mul hr).mul hs).add (hq.mul h₂)).sub
    (((hg.pow 2).const_mul 2).mul (hp.pow 2))
  refine slope (h₃.add (hp.pow 3)) ?_
  calc
    _ = P x / G x * (2*P x*(S x - sVal (G x) (A x) (B x) (Q x) (R x) (W x)) +
        S x*(P x - pVal (G x) (A x) (B x) (Q x) (R x))) := by
      simp only [pVal, sVal, sRate, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.div_apply]
      field_simp
      ring
    _ = 0 := by rw [← ep, ← es]; ring
end Differential
end Reduction

namespace Reduction
structure Jet (G A B Q R W : ℝ → ℝ) : Prop where
  cg : ContDiffOn ℝ ∞ G (Icc (-1) 1)
  ca : ContDiffOn ℝ ∞ A (Icc (-1) 1)
  cb : ContDiffOn ℝ ∞ B (Icc (-1) 1)
  cq : ContDiffOn ℝ ∞ Q (Icc (-1) 1)
  cr : ContDiffOn ℝ ∞ R (Icc (-1) 1)
  cw : ContDiffOn ℝ ∞ W (Icc (-1) 1)
  pg : ∀ x ∈ Icc (-1) 1, 0 < G x
  pq : ∀ x ∈ Ioo (-1) 1, 0 < Q x
  left : Q (-1) = 0
  dg : ∀ x ∈ Ioo (-1) 1, HasDerivAt G (A x) x
  da : ∀ x ∈ Ioo (-1) 1, HasDerivAt A (B x) x
  db : ∀ x ∈ Ioo (-1) 1, HasDerivAt B (G x * W x) x
  dq : ∀ x ∈ Ioo (-1) 1, HasDerivAt Q (R x) x
  dr : ∀ x ∈ Ioo (-1) 1, HasDerivAt R (-2+6*G x) x
  dw : ∀ x ∈ Ioo (-1) 1, HasDerivAt W ((-3*R x*W x-10*B x)/Q x) x

namespace Jet
variable {G A B Q R W : ℝ → ℝ}
def P (G A B Q R : ℝ → ℝ) := fun x => pVal (G x) (A x) (B x) (Q x) (R x)
def S (G A B Q R W : ℝ → ℝ) := fun x => sVal (G x) (A x) (B x) (Q x) (R x) (W x)

theorem dp (h : Jet G A B Q R W) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (P G A B Q R) (S G A B Q R W x / G x) x :=
  p_deriv (h.pg x ⟨hx.1.le, hx.2.le⟩).ne' (h.dg x hx) (h.da x hx) (h.db x hx)
    (h.dq x hx) (h.dr x hx)

theorem ds (h : Jet G A B Q R W) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (S G A B Q R W) (sRate (G x) (A x) (B x) (P G A B Q R x)) x :=
  s_deriv (h.pg x ⟨hx.1.le, hx.2.le⟩).ne' (h.pq x hx).ne' (h.dg x hx) (h.da x hx)
    (h.db x hx) (h.dq x hx) (h.dr x hx) (h.dw x hx)
end Jet
end Reduction

namespace Reduction.Jet
variable {G A B Q R W : ℝ → ℝ}
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

def K (G A B Q R W : ℝ → ℝ) := fun x =>
  kVal (G x) (A x) (B x) (Q x) (R x) (P G A B Q R x) (S G A B Q R W x)

theorem smoothP (h : Jet G A B Q R W) : ContDiffOn ℝ ∞ (P G A B Q R) I :=
  (((contDiffOn_const.mul h.cg).mul (contDiffOn_const.sub h.cg)).add (h.cr.mul h.ca)).add
    (h.cq.mul (h.cb.sub ((h.ca.pow 2).div h.cg (fun x hx => (h.pg x hx).ne'))))

theorem smoothS (h : Jet G A B Q R W) : ContDiffOn ℝ ∞ (S G A B Q R W) I := by
  have c₁ := (((contDiffOn_const (c := (2:ℝ))).mul (h.cg.pow 2)).mul h.ca).add
    (((contDiffOn_const (c := (2:ℝ))).mul h.cr).mul h.cb |>.mul h.cg)
  have c₂ := (((h.cg.pow 2).mul h.cw).sub
    ((contDiffOn_const (c := (2:ℝ)) |>.mul h.ca).mul h.cb)).add
    ((h.ca.pow 3).div h.cg (fun x hx => (h.pg x hx).ne'))
  exact (c₁.sub (h.cr.mul (h.ca.pow 2))).add (h.cq.mul c₂)

theorem continuousK (h : Jet G A B Q R W) : ContinuousOn (K G A B Q R W) I := by
  have g := h.cg.continuousOn
  have a := h.ca.continuousOn
  have b := h.cb.continuousOn
  have q := h.cq.continuousOn
  have r := h.cr.continuousOn
  have p := h.smoothP.continuousOn
  have s := h.smoothS.continuousOn
  have nz := fun x hx => (h.pg x hx).ne'
  have ds := (((a.pow 2).div g nz).sub ((continuousOn_const (c := (2:ℝ))).mul b)).mul p
  have c := ((p.mul ds).sub (((p.mul a).mul s).div g nz)).sub ((s.pow 2).div g nz)
  exact ((((p.mul r).mul s).add (q.mul c)).sub
    ((continuousOn_const.mul (g.pow 2)).mul (p.pow 2))).add (p.pow 3)

/-- The angular constant equals its left-axis value. -/
theorem conserved (h : Jet G A B Q R W) {x : ℝ} (hx : x ∈ J) :
    K G A B Q R W (-1) = K G A B Q R W x := by
  have hd (y : ℝ) (hy : y ∈ Ioo (-1) x) : HasDerivAt (K G A B Q R W) 0 y := by
    have hy' : y ∈ J := ⟨hy.1, hy.2.trans hx.2⟩
    exact k_deriv (h.pg y (Ioo_subset_Icc_self hy')).ne' (h.dg y hy') (h.da y hy')
      (h.db y hy') (h.dq y hy') (h.dr y hy') (h.dp hy') (h.ds hy') rfl rfl
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (K G A B Q R W) hx.1
    (h.continuousK.mono (fun z hz => ⟨hz.1, hz.2.trans hx.2.le⟩))
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
  rw [(hd y hy).deriv] at he
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_ne_zero.mpr hx.1.ne'))).symm

#print axioms conserved
end Reduction.Jet
