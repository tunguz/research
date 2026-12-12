import NegativeSystem

/- Interior continuation of smooth normalized AdS data. The first-order
system is written in flux variables, with no analyticity assumption. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global

abbrev I := Icc (-1 : ℝ) 1
abbrev J := Ioo (-1 : ℝ) 1
abbrev Model (K : ℝ) (G P Q : ℝ → ℝ) := Negative.System (-1) 1 K (-1) 1 G P Q
abbrev State := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

def flux (Q G : ℝ → ℝ) (x : ℝ) := Q x * (deriv G x / G x)
def state (G P Q : ℝ → ℝ) (x : ℝ) : State :=
  ((G x, P x, Q x), (deriv Q x, flux Q G x, flux Q P x))

def field (K : ℝ) (w : State) : State :=
  let (G,P,Q) := w.1
  let (R,U,V) := w.2
  ((G*U/Q, P*V/Q, R), (-2*1 - 6*(-1)*G, P/G - 2*1 - 2*(-1)*G,
    K/(G*P^2) - P/G - 2*(-1)*G))

variable {K B x z u v : ℝ} {G P Q H R S : ℝ → ℝ}

theorem regular {w : State} (K : ℝ) (g : 0 < w.1.1) (p : 0 < w.1.2.1)
    (q : 0 < w.1.2.2) : ContDiffAt ℝ 1 (field K) w := by
  unfold field
  fun_prop (disch := positivity)

theorem trajectory (h : Model K G P Q) (hx : x ∈ J) :
    HasDerivAt (state G P Q) (field K (state G P Q x)) x := by
  have hg := (h.pg x (Ioo_subset_Icc_self hx)).ne'
  have hp := (h.pp x (Ioo_subset_Icc_self hx)).ne'
  have hq := (h.pq x hx).ne'
  refine (((PositiveReduction.dif h.cg hx).prodMk
      ((PositiveReduction.dif h.cp hx).prodMk (PositiveReduction.dif h.cq hx))).prodMk
      ((h.acc x hx).prodMk ((h.u x hx).prodMk (h.v x hx)))).congr_deriv ?_
  simp only [state,field,flux,Prod.mk.injEq, and_true]
  constructor <;> field_simp

/-- On a connected open overlap an agreement of the state at just
one point propagates to every point. -/
theorem continuation {T : Set ℝ} {b : ℝ → State} (h : Model K G P Q)
    (op : IsOpen T) (conn : IsPreconnected T) (sub : T ⊆ J)
    (flow : ∀ t ∈ T, HasDerivAt b (field K (b t)) t)
    (hz : z ∈ T) (ini : state G P Q z = b z) : EqOn (state G P Q) b T := by
  let a := state G P Q
  have da (t) (ht : t ∈ T) : HasDerivAt a (field K (a t)) t := trajectory h (sub ht)
  have yes : IsOpen {t ∈ T | a t = b t} := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht,e⟩
    have reg : ContDiffAt ℝ 1 (field K) (a t) :=
      regular K (h.pg _ (Ioo_subset_Icc_self (sub ht)))
        (h.pp _ (Ioo_subset_Icc_self (sub ht))) (h.pq _ (sub ht))
    obtain ⟨L,U,hu,lip⟩ := reg.exists_lipschitzOnWith
    have inT : ∀ᶠ y in 𝓝 t, y ∈ T := op.mem_nhds ht
    have same : a =ᶠ[𝓝 t] b := by
      refine ODE_solution_unique_of_eventually (v := fun _ => field K) (s := fun _ => U)
        (K := L) (Eventually.of_forall (fun _ => lip)) ?_ ?_ e
      · exact (inT.mono da).and ((da t ht).continuousAt hu)
      · exact (inT.mono flow).and ((flow t ht).continuousAt
          (show U ∈ 𝓝 (b t) by rw [← e]; exact hu))
    exact inT.and same
  have no : IsOpen {t ∈ T | a t ≠ b t} := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht,ne⟩
    have dif := (da t ht).continuousAt.sub (flow t ht).continuousAt
    exact (op.eventually_mem ht).and
      ((dif.eventually (isOpen_ne.eventually_mem (sub_ne_zero.mpr ne))).mono
        (fun _ hh => sub_ne_zero.mp hh))
  intro t ht
  change a t = b t
  by_contra neq
  obtain ⟨w,_,eq,ne⟩ := conn _ _ yes no (fun y hy =>
    (eq_or_ne (a y) (b y)).imp (fun e => ⟨hy,e⟩) (fun e => ⟨hy,e⟩))
    ⟨z,hz,hz,ini⟩ ⟨t,ht,ht,neq⟩
  exact ne.2 eq.2

#print axioms trajectory
#print axioms continuation
end PC3461.Global
end
