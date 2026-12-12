import GlobalODE

/- Pull back the target solution by an arbitrary affine reparametrization.
The acceleration equation removes a possible constant rescaling of G.
The derivative of the P flux then identifies the angular constant K. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open PositiveReduction

variable {K B x z u v c : ℝ} {G P Q H R S : ℝ → ℝ}

def line (u v x : ℝ) := u*x+v

theorem dline (u v x : ℝ) : HasDerivAt (line u v) u x := by
  simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul u).add_const v)

theorem in_line {z u v : ℝ} (hz : line u v z ∈ J) :
    ∀ᶠ x in 𝓝 z, line u v x ∈ J :=
  (dline u v z).continuousAt (isOpen_Ioo.mem_nhds hz)

theorem remove_scale (h : Model K G P Q) (r : Model B H R S)
    (hu : u ≠ 0) (hz : z ∈ J) (hy : line u v z ∈ J)
    (g : H (line u v z) = c * G z)
    (q : ∀ᶠ x in 𝓝 z, S (line u v x) = c*u^2*Q x) : c = 1 := by
  have step : (fun x => deriv S (line u v x)*u) =ᶠ[𝓝 z]
      (fun x => c*u^2*deriv Q x) := by
    filter_upwards [isOpen_Ioo.eventually_mem hz, in_line hy, q.eventually_nhds] with x hx hx' eq
    exact ((dif r.cq hx').comp x (dline u v x)).unique
      (((dif h.cq hx).const_mul (c*u^2)).congr_of_eventuallyEq eq)
  have e := (((r.acc _ hy).comp z (dline u v z)).mul_const u).unique
      (((h.acc z hz).const_mul (c*u^2)).congr_of_eventuallyEq step)
  rw [g] at e
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  linarith

def pull (u v : ℝ) (H R S : ℝ → ℝ) (x : ℝ) : State :=
  let y := line u v x
  ((H y,R y,S y/u^2), (deriv S y/u,flux S H y/u, flux S R y/u))

theorem pull_flow (r : Model B H R S) (hu : u ≠ 0) (hx : line u v x ∈ J) :
    HasDerivAt (pull u v H R S) (field B (pull u v H R S x)) x := by
  have hg := (r.pg _ (Ioo_subset_Icc_self hx)).ne'
  have hp := (r.pp _ (Ioo_subset_Icc_self hx)).ne'
  have hq := (r.pq _ hx).ne'
  have d := dline u v x
  refine ((((dif r.cg hx).comp x d).prodMk (((dif r.cp hx).comp x d).prodMk
      (((dif r.cq hx).comp x d).div_const (u^2)))).prodMk
    ((((r.acc _ hx).comp x d).div_const u).prodMk
     ((((r.u _ hx).comp x d).div_const u).prodMk
      (((r.v _ hx).comp x d).div_const u)))).congr_deriv ?_
  simp only [pull, field, flux, Prod.mk.injEq]
  constructor <;> field_simp <;> trivial

private theorem same_state (h : Model K G P Q) (r : Model B H R S)
    (hu : u ≠ 0) (hz : z ∈ J) (hy : line u v z ∈ J)
    (g : ∀ᶠ x in 𝓝 z, H (line u v x) = G x)
    (p : ∀ᶠ x in 𝓝 z, R (line u v x) = P x)
    (q : ∀ᶠ x in 𝓝 z, S (line u v x) = u^2*Q x) :
    state G P Q z = pull u v H R S z := by
  have dg := ((dif r.cg hy).comp z (dline u v z)).unique
    ((dif h.cg hz).congr_of_eventuallyEq g)
  have dp := ((dif r.cp hy).comp z (dline u v z)).unique
    ((dif h.cp hz).congr_of_eventuallyEq p)
  have dq := ((dif r.cq hy).comp z (dline u v z)).unique
    (((dif h.cq hz).const_mul (u^2)).congr_of_eventuallyEq q)
  simp only [state, pull, flux, Prod.mk.injEq, g.self_of_nhds, p.self_of_nhds,
    q.self_of_nhds, ← dg, ← dp]
  have hg := (h.pg _ (Ioo_subset_Icc_self hz)).ne'
  have hp := (h.pp _ (Ioo_subset_Icc_self hz)).ne'
  refine ⟨⟨trivial,trivial,?_⟩,?_,?_,?_⟩
  · field_simp
  · rw [eq_div_iff hu]
    apply mul_left_cancel₀ hu
    linear_combination -dq
  · field_simp
  · field_simp

/-- Agreement on a neighborhood determines K and propagates throughout
any connected open part of the overlap containing that neighborhood. -/
theorem agreement (h : Model K G P Q) (r : Model B H R S)
    (hu : u ≠ 0) {T : Set ℝ} (op : IsOpen T) (conn : IsPreconnected T)
    (sub : T ⊆ J) (tar : MapsTo (line u v) T J) (hz : z ∈ T)
    (g : ∀ᶠ x in 𝓝 z, H (line u v x) = G x)
    (p : ∀ᶠ x in 𝓝 z, R (line u v x) = P x)
    (q : ∀ᶠ x in 𝓝 z, S (line u v x) = u^2*Q x) :
    K = B ∧ ∀ x ∈ T, H (line u v x) = G x ∧ R (line u v x) = P x ∧
      S (line u v x) = u^2*Q x := by
  have eq : state G P Q =ᶠ[𝓝 z] pull u v H R S := by
    filter_upwards [op.eventually_mem hz, g.eventually_nhds, p.eventually_nhds,
      q.eventually_nhds] with t ht gt pt qt
    exact same_state h r hu (sub ht) (tar ht) gt pt qt
  have ef := (trajectory h (sub hz)).unique
    ((pull_flow r hu (tar hz)).congr_of_eventuallyEq eq)
  rw [← eq.self_of_nhds] at ef
  have ev := congrArg (fun w : State => w.2.2.2) ef
  have hg := (h.pg _ (Ioo_subset_Icc_self (sub hz))).ne'
  have hp := (h.pp _ (Ioo_subset_Icc_self (sub hz))).ne'
  simp only [field, state, sub_left_inj, div_left_inj' (mul_ne_zero hg (pow_ne_zero 2 hp))] at ev
  subst B
  have total := continuation h op conn sub (fun _ ht => pull_flow r hu (tar ht))
    hz eq.self_of_nhds
  refine ⟨rfl, fun x hx => ?_⟩
  have ex := total hx
  simp only [state,pull,Prod.mk.injEq] at ex
  exact ⟨ex.1.1.symm,ex.1.2.1.symm,
    (div_eq_iff (pow_ne_zero 2 hu)).mp ex.1.2.2.symm |>.trans (mul_comm _ _)⟩

#print axioms remove_scale
#print axioms pull_flow
#print axioms agreement
end PC3461.Global
end
