import IntrinsicChart

/- The local tensor equation reduces to the proper-distance one on a neighborhood with the indicated coefficients. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Polar Section Walk
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {k : Raw} {c : Components} {x : Domain} {Λ : ℝ}

def Match (c : Components) (k : Raw) (x : Domain) :=
  ∀ᶠ y in 𝓝 x, 0<k.det y.2 ∧
    (∀ i j, c.g y i j = Distance.metric k y.2 i j) ∧ ∀ i, c.h y i = Distance.one k y.2 i

namespace Match
variable (h : Match c k x)
include h

theorem here : (∀ i j, c.g x i j = Distance.metric k x.2 i j) ∧
    ∀ i, c.h x i = Distance.one k x.2 i := h.self_of_nhds.2

theorem inv : (c.g x)⁻¹ = Matrix.of (Distance.inverse k x.2) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  have a := h.self_of_nhds.1.ne'
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_option,h.here.1,Distance.inverse,Distance.metric,
      Fin.sum_univ_two,Matrix.one_apply]
  rename_i i j
  have n : k.H.determinant x.2 ≠ 0 := a
  fin_cases i <;> fin_cases j <;> norm_num [OrbitData.gram,OrbitData.gramInverse]
  all_goals field_simp [n]; unfold OrbitData.determinant; ring

theorem near : ∀ᶠ y in 𝓝 x, Match c k y := eventually_eventually_nhds.mpr h

theorem symbol (m i j : Idx) : c.Γ x m i j = Distance.Γ k x.2 m i j := by
  have z (i j l : Idx) :
      diff i (fun y => c.g y j l) x = partialD i (fun t => Distance.metric k t j l) x.2 :=
    diff_local _ (h.mono fun _ r => r.2.1 j l)
  simp only [Components.Γ,Distance.Γ,h.inv,Matrix.of_apply,z]

theorem ricci (i j : Idx) : c.ric x i j = Distance.ric k x.2 i j := by
  have t (m : Idx) :
      diff m (fun y => c.Γ y m i j) x = partialD m (fun y => Distance.Γ k y m i j) x.2 :=
    diff_local _ (h.near.mono fun _ e => e.symbol m i j)
  have v :
      diff j (fun y => ∑ m : Idx, c.Γ y m m i) x =
        partialD j (fun y => ∑ m : Idx, Distance.Γ k y m m i) x.2 :=
    diff_local _ (h.near.mono fun _ e => Finset.sum_congr rfl fun _ _ => e.symbol _ _ _)
  simp only [Components.ric,Distance.ric,t,v,h.symbol]

theorem cov (i j : Idx) : c.cov x i j = Distance.cov k x.2 i j := by
  have t : diff i (fun y => c.h y j) x = partialD i (fun y => Distance.one k y j) x.2 :=
    diff_local _ (h.mono fun _ e => e.2.2 j)
  simp only [Components.cov,Distance.cov,t,h.symbol,h.here.2]

theorem coefficient : c.coefficient Λ x = Distance.coefficient Λ k x.2 := by
  simp only [Components.coefficient,Distance.coefficient,h.inv,Matrix.of_apply,h.here.2,h.cov]

theorem horizon (e : c.Equation Λ x) (i j : Idx) :
    Distance.ric k x.2 i j = Distance.one k x.2 i * Distance.one k x.2 j / 2 -
      (Distance.cov k x.2 i j + Distance.cov k x.2 j i)/2 + Λ * Distance.metric k x.2 i j := by
  simpa only [h.ricci,h.cov,h.here.1,h.here.2] using e i j
end Match

#print axioms Match.inv
#print axioms Match.symbol
#print axioms Match.ricci
#print axioms Match.cov
#print axioms Match.coefficient
#print axioms Match.horizon
end PC3461.Intrinsic
end
