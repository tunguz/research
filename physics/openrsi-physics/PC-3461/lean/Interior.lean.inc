/- Interior check. The first-order system is the one in FORMAL_SCOPE.md.
   G,P,Q are the reconstruction variables. u,v are *positive-sign*
   log derivatives, so the challenge's radial one-form component is -u. -/

open Filter Topology

namespace OrbitFlow

def U (Λ c G P Q R u : ℝ) := (P/G - 2*c - 2*Λ*G - R*u)/Q
def V (Λ k G P Q R v : ℝ) := (k^2/(G*P^2) - P/G - 2*Λ*G - R*v)/Q
def T (k G P : ℝ) := k/(G*P^2)
def dD (G Q R u : ℝ) := (R-Q*u)/G
def ddD (Λ G P Q R u : ℝ) := -dD G Q R u * u - 4*Λ - P/G^2

def energy (Λ c k G P Q R u v : ℝ) : ℝ :=
  R*(2*u + v) - Q*(u^2 + u*v + v^2) -
  2*(P/G - 2*c - 2*Λ*G) - (k^2/(G*P^2) - P/G - 2*Λ*G)

end OrbitFlow
open OrbitFlow

/-- Analytic input for the vacuum equations. Only the flux needs continuity
at the endpoints for the mean-value argument. The Q zero at a fixes it. -/
structure InteriorFlow (Λ c k a b : ℝ) (G P Q R u v om : ℝ → ℝ) : Prop where
  posG : ∀ x ∈ Ioo a b, 0 < G x
  posP : ∀ x ∈ Ioo a b, 0 < P x
  posQ : ∀ x ∈ Ioo a b, 0 < Q x
  left : Q a = 0
  flux : ContinuousOn (fun x => Q x * energy Λ c k (G x) (P x) (Q x) (R x) (u x) (v x)) (Icc a b)
  dG : ∀ x ∈ Ioo a b, HasDerivAt G (G x * u x) x
  dP : ∀ x ∈ Ioo a b, HasDerivAt P (P x * v x) x
  dQ : ∀ x ∈ Ioo a b, HasDerivAt Q (R x) x
  dR : ∀ x ∈ Ioo a b, HasDerivAt R (-2*c - 6*Λ*G x) x
  du : ∀ x ∈ Ioo a b, HasDerivAt u (U Λ c (G x) (P x) (Q x) (R x) (u x)) x
  dv : ∀ x ∈ Ioo a b, HasDerivAt v (V Λ k (G x) (P x) (Q x) (R x) (v x)) x
  dom : ∀ x ∈ Ioo a b, HasDerivAt om (T k (G x) (P x)) x

namespace InteriorFlow

variable {Λ c k a b : ℝ} {G P Q R u v om : ℝ → ℝ} {x : ℝ}

private theorem slopeEq {f : ℝ → ℝ} {s r : ℝ}
    (hf : HasDerivAt f s x) (he : s = r) : HasDerivAt f r x := he ▸ hf

set_option maxHeartbeats 2000000 in
theorem flux_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => Q y * energy Λ c k (G y) (P y) (Q y) (R y) (u y) (v y)) 0 x := by
  have hg := h.dG x hx
  have hp := h.dP x hx
  have hq := h.dQ x hx
  have hr := h.dR x hx
  have hu := h.du x hx
  have hv := h.dv x hx
  have g0 := (h.posG x hx).ne'
  have p0 := (h.posP x hx).ne'
  have q0 := (h.posQ x hx).ne'
  have hgp := hp.div hg g0
  have hk := (hasDerivAt_const x (k^2)).div (hg.mul (hp.pow 2))
    (mul_ne_zero g0 (pow_ne_zero 2 p0))
  have hΛ := hg.const_mul (2*Λ)
  have h₁ := (hgp.sub_const (2*c)).sub hΛ
  have h₂ := (hk.sub hgp).sub hΛ
  have h₃ := (hr.mul ((hu.const_mul 2).add hv)).sub
    (hq.mul (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)))
  refine slopeEq (hq.mul ((h₃.sub (h₁.const_mul 2)).sub h₂)) ?_
  simp only [U, V, energy, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

theorem energy_zero (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    energy Λ c k (G x) (P x) (Q x) (R x) (u x) (v x) = 0 := by
  let f := fun y => Q y * energy Λ c k (G y) (P y) (Q y) (R y) (u y) (v y)
  have fc : ContinuousOn f (Icc a x) :=
    h.flux.mono (fun y hy => ⟨hy.1, hy.2.trans hx.2.le⟩)
  have fd : ∀ y ∈ Ioo a x, HasDerivAt f 0 y :=
    fun y hy => h.flux_deriv ⟨hy.1, hy.2.trans hx.2⟩
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f hx.1 fc
    (fun y hy => (fd y hy).differentiableAt.differentiableWithinAt)
  rw [(fd y hy).deriv] at he
  have he' := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hx.1.ne')
  have ha : f a = 0 := by simp [f, h.left]
  rw [ha, sub_zero] at he'
  exact (mul_eq_zero.mp he').resolve_left (h.posQ x hx).ne'

private theorem D_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => Q y / G y) (dD (G x) (Q x) (R x) (u x)) x := by
  have g0 := (h.posG x hx).ne'
  refine slopeEq ((h.dQ x hx).div (h.dG x hx) g0) ?_
  unfold dD
  field_simp

private theorem dD_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => dD (G y) (Q y) (R y) (u y))
      (ddD Λ (G x) (P x) (Q x) (R x) (u x)) x := by
  have g0 := (h.posG x hx).ne'
  have q0 := (h.posQ x hx).ne'
  refine slopeEq (((h.dR x hx).sub ((h.dQ x hx).mul (h.du x hx))).div (h.dG x hx) g0) ?_
  simp only [ddD, dD, U, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

private theorem T_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => T k (G y) (P y))
      (-(u x + 2*v x) * T k (G x) (P x)) x := by
  have g0 := (h.posG x hx).ne'
  have p0 := (h.posP x hx).ne'
  refine slopeEq ((hasDerivAt_const x k).div ((h.dG x hx).mul ((h.dP x hx).pow 2))
    (mul_ne_zero g0 (pow_ne_zero 2 p0))) ?_
  unfold T
  field_simp
  ring

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

private def H (p D w : ℝ) : Mat2 := !![p, p*w; p*w, p*w^2+D/p]
private def Hinv (p D w : ℝ) : Mat2 := D⁻¹ • !![p*w^2+D/p, -(p*w); -(p*w), p]

private def J (p D w v d t : ℝ) : Mat2 :=
  !![p*v, p*v*w+p*t;
     p*v*w+p*t, p*v*w^2+p*(2*w*t)+(d-D*v)/p]

private def K (p D w v d t u v' d' : ℝ) : Mat2 :=
  let m := p*(v^2+v')
  let n := m*w-p*u*t
  !![m, n; n, m*w^2 - 2*p*u*w*t + 2*p*t^2 + (d'-2*d*v+D*(v^2-v'))/p]

private theorem J_calc {D : ℝ → ℝ} {v₀ d t : ℝ}
    (hp : HasDerivAt P (P x * v₀) x) (hd : HasDerivAt D d x)
    (hw : HasDerivAt om t x) (p0 : P x ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun y => H (P y) (D y) (om y) i j)
      (J (P x) (D x) (om x) v₀ d t i j) x := by
  fin_cases i <;> fin_cases j
  · exact hp
  · exact hp.mul hw
  · exact hp.mul hw
  · refine slopeEq ((hp.mul (hw.pow 2)).add (hd.div hp p0)) ?_
    simp [J]
    field_simp

private theorem K_calc {D d t : ℝ → ℝ} {u₀ v' d' : ℝ}
    (hp : HasDerivAt P (P x * v x) x) (hd : HasDerivAt D (d x) x)
    (hw : HasDerivAt om (t x) x) (hv : HasDerivAt v v' x)
    (he : HasDerivAt d d' x) (ht : HasDerivAt t (-(u₀+2*v x)*t x) x)
    (p0 : P x ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun y => J (P y) (D y) (om y) (v y) (d y) (t y) i j)
      (K (P x) (D x) (om x) (v x) (d x) (t x) u₀ v' d' i j) x := by
  have m := hp.mul hv
  have n := (m.mul hw).add (hp.mul ht)
  fin_cases i <;> fin_cases j
  · refine slopeEq m ?_
    simp [K]
    ring
  · refine slopeEq n ?_
    simp [K]
    ring
  · refine slopeEq n ?_
    simp [K]
    ring
  · refine slopeEq (((m.mul (hw.pow 2)).add (hp.mul ((hw.const_mul 2).mul ht))).add
      ((he.sub (hd.mul hv)).div hp p0)) ?_
    simp [K]
    field_simp
    ring

private theorem det_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    HasDerivAt (horizonData G P (fun y => Q y / G y) om).determinant (dD (G x) (Q x) (R x) (u x)) x := by
  refine (h.D_deriv hx).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact horizonData_det G P _ om (h.posP y hy).ne'

private theorem det_deriv2 (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    iteratedDeriv 2 (horizonData G P (fun y => Q y / G y) om).determinant x =
      ddD Λ (G x) (P x) (Q x) (R x) (u x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ((h.dD_deriv hx).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (h.det_deriv hy).deriv

private theorem hRadial_eq (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    (horizonData G P (fun y => Q y / G y) om).hRadial x = -u x := by
  change -deriv G x / G x = -u x
  rw [(h.dG x hx).deriv]
  have g0 := (h.posG x hx).ne'
  field_simp

private theorem hRadial_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    deriv (horizonData G P (fun y => Q y / G y) om).hRadial x =
      -U Λ c (G x) (P x) (Q x) (R x) (u x) := by
  refine ((h.du x hx).neg.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact h.hRadial_eq hy

private theorem gram_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    (horizonData G P (fun y => Q y / G y) om).gramDerivative x =
      J (P x) (Q x/G x) (om x) (v x) (dD (G x) (Q x) (R x) (u x)) (T k (G x) (P x)) := by
  ext i j
  exact (J_calc (h.dP x hx) (h.D_deriv hx) (h.dom x hx) (h.posP x hx).ne' i j).deriv

private theorem gram_flux_deriv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b)
    (i j : Fin 2) :
    let z := horizonData G P (fun y => Q y / G y) om
    let d := dD (G x) (Q x) (R x) (u x)
    let t := T k (G x) (P x)
    deriv (fun y => z.determinant y * z.gramDerivative y i j) x =
      d * J (P x) (Q x/G x) (om x) (v x) d t i j +
      Q x/G x * K (P x) (Q x/G x) (om x) (v x) d t (u x)
        (V Λ k (G x) (P x) (Q x) (R x) (v x)) (ddD Λ (G x) (P x) (Q x) (R x) (u x)) i j := by
  have hj := K_calc (h.dP x hx) (h.D_deriv hx) (h.dom x hx) (h.dv x hx) (h.dD_deriv hx)
    (h.T_deriv hx) (h.posP x hx).ne' i j
  refine (((h.D_deriv hx).mul hj).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [h.gram_deriv hy, horizonData_det G P _ om (h.posP y hy).ne']
  rfl


set_option maxHeartbeats 2000000 in
private theorem trace_calc (p D w v d t : ℝ) (hp : p ≠ 0) (hd : D ≠ 0) :
    let S := Hinv p D w * J p D w v d t
    Matrix.trace (S * S) = (d/D)^2 - 2*(v*(d/D-v) - p^2*t^2/D) := by
  simp [Matrix.trace, Fin.sum_univ_two, Hinv, J]
  field_simp
  ring

set_option maxHeartbeats 3000000 in
private theorem angular_calc (Λ g p D w u v d t : ℝ)
    (hg : g ≠ 0) (hp : p ≠ 0) (hd : D ≠ 0) (i j : Fin 2) :
    let B := (p^2*t^2 - p/g^2 - 2*Λ - (D*u+d)*v)/D
    let J₀ := J p D w v d t
    let K₀ := K p D w v d t u B (-d*u - 4*Λ - p/g^2)
    (-(d * J₀ i j + D * K₀ i j)/2) + D/2 * (J₀ * Hinv p D w * J₀) i j =
      H p D w i 0 / g * (H p D w j 0 / g) / 2 - D * (-u) * J₀ i j / 2 + Λ * H p D w i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Hinv, H, J, K] <;>
    field_simp <;> ring

private theorem flow_v (Λ k g p q r u v : ℝ) (hg : g ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    V Λ k g p q r v =
    (p^2 * T k g p ^ 2 - p/g^2 - 2*Λ - (q/g*u + dD g q r u)*v)/(q/g) := by
  unfold V T dD
  field_simp
  ring

private theorem gram_inv (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    (horizonData G P (fun y => Q y / G y) om).gramInverse x =
      Hinv (P x) (Q x/G x) (om x) := by
  unfold OrbitData.gramInverse
  rw [horizonData_det G P _ om (h.posP x hx).ne']
  rfl

theorem angular (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) (i j : Fin 2) :
    let z := horizonData G P (fun y => Q y / G y) om
    z.ricciAngular x i j = z.hAngular x i * z.hAngular x j / 2 -
      z.determinant x * z.hRadial x * z.gramDerivative x i j / 2 + Λ * z.gram x i j := by
  have hg := (h.posG x hx).ne'
  have hp := (h.posP x hx).ne'
  have hq := (h.posQ x hx).ne'
  dsimp only [OrbitData.ricciAngular, OrbitData.hAngular]
  rw [h.gram_flux_deriv hx i j, h.gram_deriv hx, h.gram_inv hx, h.hRadial_eq hx,
    horizonData_det G P _ om hp, flow_v Λ k (G x) (P x) (Q x) (R x) (u x) (v x) hg hp hq]
  exact angular_calc Λ (G x) (P x) (Q x/G x) (om x) (u x) (v x)
    (dD (G x) (Q x) (R x) (u x)) (T k (G x) (P x)) hg hp (div_ne_zero hq hg) i j

set_option maxHeartbeats 1000000 in
theorem radial (h : InteriorFlow Λ c k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    let z := horizonData G P (fun y => Q y / G y) om
    z.ricciRadial x = z.hRadial x ^ 2 / 2 - deriv z.hRadial x -
      deriv z.determinant x * z.hRadial x / (2 * z.determinant x) + Λ / z.determinant x := by
  have hg := (h.posG x hx).ne'
  have hp := (h.posP x hx).ne'
  have hq := (h.posQ x hx).ne'
  dsimp only [OrbitData.ricciRadial]
  rw [h.det_deriv2 hx, (h.det_deriv hx).deriv, h.gram_inv hx, h.gram_deriv hx,
    h.hRadial_eq hx, h.hRadial_deriv hx, horizonData_det G P _ om hp,
    trace_calc _ _ _ _ _ _ hp (div_ne_zero hq hg)]
  apply sub_eq_zero.mp
  calc
    _ = energy Λ c k (G x) (P x) (Q x) (R x) (u x) (v x) / (2 * Q x) := by
      unfold ddD dD U T energy
      field_simp
      ring
    _ = 0 := by rw [h.energy_zero hx, zero_div]

end InteriorFlow

/-- First-order dynamics and regularity of the flux at the left axis
suffice for the interior equations as stated in the benchmark. -/
theorem vacuum_of_flow {Λ c k a b : ℝ} {G P Q R u v om : ℝ → ℝ}
    (h : InteriorFlow Λ c k a b G P Q R u v om) :
    VacuumEquations Λ a b (horizonData G P (fun x => Q x / G x) om) :=
  ⟨fun _ hx => h.radial hx, fun _ hx i j => h.angular hx i j⟩

#print axioms vacuum_of_flow
