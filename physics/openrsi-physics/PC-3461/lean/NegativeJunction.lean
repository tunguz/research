import NegativeMatching

/- The two profiles are given in their respective inward volume coordinates.
   At a successful match they agree on a whole neighborhood after reflection. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeJunction
open OrbitFlow NegativeMatching

private abbrev State := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

private def field (k : ℝ) (w : State) : State :=
  let (G,P,Q) := w.1
  let (R,u,v) := w.2
  ((G*u, P*v, R), (-2*1 - 6*(-1)*G, U (-1) 1 G P Q R u, V (-1) k G P Q R v))

private theorem regular {w : State} (k : ℝ) (g : 0 < w.1.1) (p : 0 < w.1.2.1)
    (q : 0 < w.1.2.2) : ContDiffAt ℝ 1 (field k) w := by
  unfold field U V
  fun_prop (disch := positivity)

variable {a b c d k x y N : ℝ} {G P Q R u v om A B C D i j ω : ℝ → ℝ}

private def state (G P Q R u v : ℝ → ℝ) (t : ℝ) : State :=
  ((G t, P t, Q t), (R t, u t, v t))

private def reflected (G P Q R u v : ℝ → ℝ) (x y t : ℝ) : State :=
  let z := y - (t - x)
  ((G z, P z, Q z), (-R z, -u z, -v z))

private theorem forward (h : InteriorFlow (-1) 1 k a b G P Q R u v om) (hx : x ∈ Ioo a b) :
    HasDerivAt (state G P Q R u v) (field k (state G P Q R u v x)) x :=
  ((h.dG _ hx).prodMk ((h.dP _ hx).prodMk (h.dQ _ hx))).prodMk
    ((h.dR _ hx).prodMk ((h.du _ hx).prodMk (h.dv _ hx)))

private theorem backward (h : InteriorFlow (-1) 1 k a b G P Q R u v om)
    {t : ℝ} (ht : y - (t - x) ∈ Ioo a b) :
    HasDerivAt (reflected G P Q R u v x y) (field k (reflected G P Q R u v x y t)) t := by
  have dh : HasDerivAt (fun z => y - (z - x)) (-1) t :=
    ((hasDerivAt_id' t).sub_const x).const_sub y
  refine ((((h.dG _ ht).comp t dh).prodMk
    (((h.dP _ ht).comp t dh).prodMk ((h.dQ _ ht).comp t dh))).prodMk
    (((h.dR _ ht).comp t dh).fun_neg.prodMk
      (((h.du _ ht).comp t dh).fun_neg.prodMk ((h.dv _ ht).comp t dh).fun_neg))).congr_deriv ?_
  simp [reflected, field, U, V]

private theorem unique {A B : ℝ → State} (h : A x = B x)
    (r : ContDiffAt ℝ 1 (field k) (A x))
    (da : ∀ᶠ t in 𝓝 x, HasDerivAt A (field k (A t)) t)
    (db : ∀ᶠ t in 𝓝 x, HasDerivAt B (field k (B t)) t) :
    A =ᶠ[𝓝 x] B := by
  obtain ⟨L, S, hS, lip⟩ := r.exists_lipschitzOnWith
  refine ODE_solution_unique_of_eventually (v := fun _ => field k) (s := fun _ => S)
    (K := L) (Eventually.of_forall (fun _ => lip)) ?_ ?_ h
  · exact da.and (da.self_of_nhds.continuousAt hS)
  · exact db.and (db.self_of_nhds.continuousAt (show S ∈ 𝓝 (B x) by rw [← h]; exact hS))

/-- At an interior section with the scale of the right chart already fixed
by equality of Q, a scalar velocity match suffices. Both inward derivatives
are compared before reversing the right coordinate. The last assertion
gives equality on an open overlap, so no higher order gluing tests remain.
Neither flow is assumed regular at a second axis. -/
theorem glue (left : InteriorFlow (-1) 1 k a b G P Q R u v om)
    (right : InteriorFlow (-1) 1 k c d A B C D i j ω)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d)
    (hG : G x = A y) (hP : P x = B y) (hQ : Q x = C y) (hN : 3 ≤ N)
    (hl : R x / Real.sqrt (Q x) = -N) (hr : D y / Real.sqrt (C y) = N)
    (hu : |Real.sqrt (Q x) * u x| < 1) (hv : |Real.sqrt (Q x) * v x| < 1)
    (hi : |Real.sqrt (C y) * i y| < 1) (hj : |Real.sqrt (C y) * j y| < 1)
    (matchEq : (Real.sqrt (Q x) * v x - Real.sqrt (Q x) * u x) +
      (Real.sqrt (C y) * j y - Real.sqrt (C y) * i y) = 0) :
    deriv G x = -deriv A y ∧ deriv P x = -deriv B y ∧ deriv Q x = -deriv C y ∧
    ∀ᶠ t in 𝓝 x, G t = A (y - (t - x)) ∧ P t = B (y - (t - x)) ∧
      Q t = C (y - (t - x)) := by
  have l := shell_of_flow left hx (Real.sq_sqrt (left.posQ x hx).le).symm
  have r := shell_of_flow right hy (Real.sq_sqrt (right.posQ y hy).le).symm
  rw [hl] at l
  rw [hr, ← hG, ← hP] at r
  obtain ⟨ui, vj⟩ := (opposite_iff hN l r hu hv hi hj).mp matchEq
  have q0 := (Real.sqrt_pos.mpr (left.posQ x hx)).ne'
  rw [← hQ, ← mul_neg] at ui vj
  have eu := mul_left_cancel₀ q0 ui
  have ev := mul_left_cancel₀ q0 vj
  rw [← hQ] at hr
  have eR : R x = -D y := by
    rw [(div_eq_iff q0).mp hl, (div_eq_iff q0).mp hr, neg_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(left.dG x hx).deriv, (right.dG y hy).deriv, hG, eu, mul_neg]
  · rw [(left.dP x hx).deriv, (right.dP y hy).deriv, hP, ev, mul_neg]
  · rw [(left.dQ x hx).deriv, (right.dQ y hy).deriv, eR]
  have idAt : state G P Q R u v x = reflected A B C D i j x y x := by
    simp only [state, reflected, sub_self, sub_zero, hG, hP, hQ, eR, eu, ev]
  have reg : ContDiffAt ℝ 1 (field k) (state G P Q R u v x) :=
    regular k (left.posG x hx) (left.posP x hx) (left.posQ x hx)
  have near : ∀ᶠ t in 𝓝 x, y - (t - x) ∈ Ioo c d := by
    have h : ContinuousAt (fun t => y - (t - x)) x := by fun_prop
    exact h (by simpa using isOpen_Ioo.mem_nhds hy)
  have leftNear : ∀ᶠ t in 𝓝 x, t ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
  have same := unique idAt reg (leftNear.mono (fun _ ht => forward left ht))
    (near.mono (fun _ ht => backward right ht))
  filter_upwards [same] with t ht
  exact ⟨congrArg (fun w => w.1.1) ht, congrArg (fun w => w.1.2.1) ht,
    congrArg (fun w => w.1.2.2) ht⟩

#print axioms glue
end PC3461.NegativeJunction
end
