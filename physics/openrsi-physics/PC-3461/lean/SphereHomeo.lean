import SpherePatches

/- Transport between the complex pair used by the action and the
Euclidean sphere, with compactness and simple connectivity. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open Global LensTorus

def vect (z : ℂ × ℂ) : C2 := WithLp.toLp 2 ![z.1,z.2]
def pair (x : C2) := (x 0,x 1)

theorem continuous_vect : Continuous vect := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_pair : Continuous pair :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1)

theorem back (x : C2) : vect (pair x) = x := by
  ext i
  fin_cases i <;> rfl

theorem on_sphere (x : C2) : x ∈ Metric.sphere (0 : C2) 1 ↔ pair x ∈ LensTorus.Sphere := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [mem_sphere_zero_iff_norm]
  change ‖x‖ = 1 ↔ ‖x 0‖^2+‖x 1‖^2 = 1
  simp only [Fin.sum_univ_two] at h
  rw [← h]
  constructor
  · intro he; rw [he,one_pow]
  intro he
  nlinarith [norm_nonneg x]

def identify : S3 ≃ₜ Round where
  toFun z := ⟨vect z.val,(on_sphere _).mpr z.property⟩
  invFun z := ⟨pair z.val,(on_sphere _).mp z.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (back z.val)
  continuous_toFun := (continuous_vect.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pair.comp continuous_subtype_val).subtype_mk _

theorem simple : SimplyConnectedSpace S3 := by
  let p : S3 := ⟨(0,1),by simp [LensTorus.Sphere]⟩
  let q : S3 := ⟨(1,0),by simp [LensTorus.Sphere]⟩
  have ne : identify q ≠ identify p := fun e =>
    one_ne_zero (α:=ℂ) (congrArg (fun z : S3 => z.val.1) (identify.injective e))
  have := round_simple _ _ ne
  exact identify.toHomotopyEquiv.simplyConnectedSpace

theorem compact : CompactSpace S3 := by
  have : CompactSpace Round :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:C2) 1)
  exact identify.symm.compactSpace

theorem local_paths : LocallyPathConnectedSpace S3 := by
  have : LocallyPathConnectedSpace Round := by
    constructor
    intro x
    rw [hasBasis_self]
    intro U hU
    let p : S3 := ⟨(0,1),by simp [LensTorus.Sphere]⟩
    let q : S3 := ⟨(1,0),by simp [LensTorus.Sphere]⟩
    have ne : identify q ≠ identify p := fun e =>
      one_ne_zero (α:=ℂ) (congrArg (fun z : S3 => z.val.1) (identify.injective e))
    have ex : ∃ z : Round, x ≠ z := by
      by_cases h : x = identify p
      · exact ⟨identify q,h ▸ ne.symm⟩
      exact ⟨identify p,h⟩
    obtain ⟨z,hz⟩ := ex
    let V : Set Round := {z}ᶜ
    let y : V := ⟨x,hz⟩
    have : LocallyPathConnectedSpace V := (patch z).symm.locallyPathConnectedSpace
    have op : IsOpen V := isClosed_singleton.isOpen_compl
    obtain ⟨w,⟨hw,cw⟩,e⟩ := (path_connected_basis y).mem_iff.mp
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
    exact ⟨Subtype.val '' w,op.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hw,
      cw.image continuous_subtype_val,image_subset_iff.mpr e⟩
  exact identify.symm.locallyPathConnectedSpace

#print axioms on_sphere
#print axioms simple
#print axioms compact
#print axioms local_paths
end PC3461.Spherical
end
