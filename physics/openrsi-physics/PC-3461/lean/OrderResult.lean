import OrderExchange

/- The order is intrinsic under axis exchange. On the admissible
parameters off the affine locus it counts the zeros of G'''/G and
is locally constant, including under variations of K. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def defect (u : Root) :=
  u.val.2.2 - 4*u.val.1*u.val.2.1*(1-u.val.1)*(u.val.2.1-u.val.1)

theorem open_locus : IsOpen {u | nonlinear u} := by
  have e : {u | nonlinear u}={u | defect u ≠ 0} := by ext u; simp [nonlinear,defect,sub_eq_zero]
  rw [e]
  exact isOpen_ne.preimage (show Continuous defect by unfold defect; fun_prop)

theorem local_order {u : Root} (h : nonlinear u) :
    ∀ᶠ v in 𝓝 u, nonlinear v ∧ order v=order u ∧
      ∀ (r : ℝ) (g p q : ℝ → ℝ), Negative.System (-1) 1 v.val.2.2 0 r g p q →
        g 0=v.val.1 → p 0=v.val.2.1 → derivWithin q (Icc 0 r) 0=1 →
        (nodes g r).Finite ∧ (nodes g r).ncard=order u := by
  filter_upwards [stable h,open_locus.eventually_mem h] with v e l
  refine ⟨l,e,?_⟩
  intro r g p q b i j d
  rw [← e]
  exact count l b i j d

theorem order_classification :
    (∀ u, order (swap u)=order u) ∧
    ∀ u, nonlinear u →
      (zeros u).Finite ∧
      (∀ᶠ v in 𝓝 u, order v=order u) ∧
      (∀ (r : ℝ) (g p q : ℝ → ℝ), Negative.System (-1) 1 u.val.2.2 0 r g p q →
        g 0=u.val.1 → p 0=u.val.2.1 → derivWithin q (Icc 0 r) 0=1 →
        (nodes g r).Finite ∧ (nodes g r).ncard=order u) ∧
      ∃ g : ℝ → Triple → ℝ,
        (∀ t ∈ zeros u, AnalyticAt ℝ (g t) u.val ∧ g t u.val=t) ∧
        ∀ᶠ v in 𝓝 u, BijOn (fun t => g t v.val) (zeros u) (zeros v) :=
  ⟨swap_invariant,fun _ h => ⟨(locations h).1,stable h,
    fun _ _ _ _ => count h,(locations h).2⟩⟩

#print axioms local_order
#print axioms order_classification
end PC3461.Nodal
end
