import SourcePairData
import NullSpatial

/- Spatial frames and their reciprocal bases. The trace of a bilinear
form against a nonsingular metric is independent of the chosen frame. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Intrinsic.Scalar
open PC3461.Field PC3461.Action Geodesic LensTorus Section
attribute [local instance] iD iD' iM iM' iT iT'

def frame (f : Domain → T) (x : Domain) (i : Idx) := fderiv ℝ f x (Intrinsic.basis i)

def coframe (c : Components) (x : Domain) (e : Idx → T) (i : Idx) :=
  ∑ j, (c.g x)⁻¹ i j • e j

def Reciprocal (g : MetricForm) (e d : Idx → T) := ∀ z, ∑ i, g (d i) z • e i=z

theorem expansion {f : Domain → T} {x : Domain} (h : Function.Bijective (fderiv ℝ f x)) (z : T) :
    ∃ c : Idx → ℝ, ∑ i, c i • frame f x i=z := by
  obtain ⟨y,rfl⟩ := h.2 z
  let c : Idx → ℝ := fun i => i.elim y.2 ![y.1.1*(2*Real.pi),y.1.2*(2*Real.pi)]
  have eq : ∑ i, c i • Intrinsic.basis i=y := by
    have ne : Real.pi ≠ 0 := Real.pi_ne_zero
    apply Prod.ext
    · apply Prod.ext <;> simp [Fintype.sum_option,Fin.sum_univ_two,c,Intrinsic.basis,radians] <;> field_simp
    simp [Fintype.sum_option,Fin.sum_univ_two,c,Intrinsic.basis,radians]
  refine ⟨c,?_⟩
  simpa only [map_sum,map_smul,frame] using congrArg (fderiv ℝ f x) eq

variable {g : MetricForm} {e d p q : Idx → T}

theorem Reciprocal.other (h : Reciprocal g e d) (n : g.IsInvertible) (z : T) :
    ∑ i, g z (e i) • d i = z := by
  obtain ⟨M,l⟩ := n
  have inj : Function.Injective g := by rw [←l]; exact M.injective
  apply inj
  apply ContinuousLinearMap.ext
  intro t
  have ht := congrArg (g z) (h t)
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at ht ⊢
  simpa only [mul_comm] using ht

theorem change (n : g.IsInvertible) (h : Reciprocal g e d) (l : Reciprocal g p q)
    (K : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) : ∑ i, K (e i) (d i) = ∑ i, K (p i) (q i) := by
  calc
    _ = ∑ i, ∑ j, g (q j) (e i) * K (p j) (d i) := by
      apply Finset.sum_congr rfl
      intro i _
      have t := congrArg (fun z => K z (d i)) (l (e i))
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at t
      exact t.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have t := congrArg (K (p j)) (h.other n (q j))
      simp only [map_sum,map_smul,smul_eq_mul] at t
      exact t

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {a : H} {f : Domain → T} {x : Domain}

theorem reciprocal (u : f x ∈ (A.coord a).source) (rank : Function.Bijective (fderiv ℝ f x)) :
    Reciprocal (A.g a (f x)) (frame f x)
      (coframe (pull (A.g a) (A.h a) f) x (frame f x)) := by
  let c := pull (A.g a) (A.h a) f
  let g := A.g a (f x)
  let d := coframe c x (frame f x)
  have b := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (invertible u rank))
  have t (i j : Idx) : g (d i) (frame f x j) = if i=j then 1 else 0 := by
    simp only [d,coframe,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    exact (congrArg (fun M => M i j) b).trans Matrix.one_apply
  intro z
  obtain ⟨v,e⟩ := expansion rank z
  have m (i : Idx) : g (d i) z=v i := by
    rw [← e]
    simp only [map_sum,map_smul,smul_eq_mul,t,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  change ∑ i, g (d i) z • frame f x i=z
  simp only [m,e]

#print axioms change
#print axioms reciprocal
end PC3461.Intrinsic.Scalar
end
