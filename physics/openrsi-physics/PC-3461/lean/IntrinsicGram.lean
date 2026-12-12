import IntrinsicChart
import NormalBridge

/- Positivity makes the metric matrix nonsingular in every test
chart, with the actual angular basis used by the tensor equation. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Section
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {p : H} {x : Domain} {f : Domain → T}

theorem basis_kernel (v : Idx → ℝ) (h : ∑ i, v i • basis i=0) : v=0 := by
  have a := congrArg (fun y : Domain => y.1.1) h
  have b := congrArg (fun y : Domain => y.1.2) h
  have c := congrArg (fun y : Domain => y.2) h
  have pos : Real.pi ≠ 0 := Real.pi_ne_zero
  simp [Fintype.sum_option,Fin.sum_univ_two,basis,radians,pos] at a b c
  funext i
  cases i
  · exact c
  rename_i i
  fin_cases i
  · exact a
  exact b

theorem invertible (u : f x ∈ (A.coord p).source)
    (rank : Function.Bijective (fderiv ℝ f x)) :
    IsUnit ((pull (A.g p) (A.h p) f).g x) := by
  let B := fderiv ℝ f x
  let G := A.g p (f x)
  let M := (pull (A.g p) (A.h p) f).g x
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  let q := ∑ i, v i • basis i
  have zero (i : Idx) : G (B (basis i)) (B q)=0 := by
    have h := congrFun hv i
    change ∑ j, G (B (basis i)) (B (basis j))*v j=0 at h
    simp only [q,map_sum,map_smul,smul_eq_mul]
    simpa only [mul_comm] using h
  have z : G (B q) (B q)=0 := by
    have z' : ∀ w, G (B q) w = ∑ i, v i * G (B (basis i)) w := by
      intro w
      simp only [q,map_sum,map_smul,_root_.sum_apply,
        _root_.smul_apply,smul_eq_mul]
    simp [z',zero]
  have j : B q=0 := by
    by_contra m
    exact (A.positive p _ u _ m).ne' z
  exact basis_kernel v (rank.1 (j.trans (map_zero B).symm))

#print axioms invertible
end PC3461.Intrinsic
end
