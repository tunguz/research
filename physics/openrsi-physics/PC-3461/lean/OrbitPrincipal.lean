import OrbitPath

/- Local geometric input at a principal orbit is the triviality
of its stabilizer action on a transverse slice. Effectiveness then
rules out nonidentity elements in any principal stabilizer. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global

structure LocalData (P Q : Rod) (H : Type*) [TopologicalSpace H] [AddAction Torus H]
    extends Interval H where
  effective : ∀ t : Torus, (∀ y : H, t +ᵥ y = y) → t = 0
  principal : ∀ y : H, (σ y).val ∈ J → ∀ t : Torus, t +ᵥ y = y → ∀ᶠ z in 𝓝 y, t +ᵥ z = z
  prim₁ : IsCoprime P.1 P.2
  prim₂ : IsCoprime Q.1 Q.2
  left : ∀ y : H, (σ y).val = -1 → ∀ t : Torus, t +ᵥ y = y ↔ ∃ s, circle P s = t
  right : ∀ y : H, (σ y).val = 1 → ∀ t : Torus, t +ᵥ y = y ↔ ∃ s, circle Q s = t

namespace LocalData
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] [T2Space H]
    [ContinuousVAdd Torus H] {P Q : Rod} (h : LocalData P Q H)

theorem free {f : Segment → H} (cf : Continuous f) (ef : Function.RightInverse f h.σ)
    (x : Segment) (hx : x.val ∈ J) (t : Torus) (ht : t +ᵥ f x = f x) : t = 0 := by
  let U := (Subtype.val : Segment → ℝ) ⁻¹' J
  have image : Subtype.val '' U = J := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    exact fun hz => ⟨⟨z,Ioo_subset_Icc_self hz⟩,hz,rfl⟩
  have conn : IsPreconnected U := by
    rw [← IsInducing.subtypeVal.isPreconnected_image,image]
    exact isPreconnected_Ioo
  have dense (y : Segment) : y ∈ closure U := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,image,
      show closure J = I from closure_Ioo (by norm_num)]
    exact y.property
  let F (y : Segment) := t +ᵥ f y
  have cF : Continuous F := continuous_const.vadd cf
  let R (y z : Segment) := F y = f y → F z = f z
  have loc (y) (hy : y ∈ U) : ∀ᶠ z in 𝓝[U] y, R y z ∧ R z y := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases e : F y = f y
    · have hfy : (h.σ (f y)).val ∈ J := by rw [ef y]; exact hy
      filter_upwards [(cf.tendsto y).eventually (h.principal _ hfy t e)] with z hz
      exact ⟨fun _ => hz,fun _ => e⟩
    filter_upwards [(isClosed_eq cF cf).isOpen_compl.mem_nhds e] with z hz
    exact ⟨fun ey => (e ey).elim,fun ez => (hz ez).elim⟩
  have fixed : EqOn F f U := fun _ hy =>
    conn.induction₂' R loc (fun _ _ _ _ _ _ i j => j ∘ i) hx hy ht
  apply h.effective
  intro y
  let z := h.σ y
  have eq : t +ᵥ f z = f z := fixed.closure cF cf (dense z)
  obtain ⟨s,hs⟩ := (h.fibers (f z) y).mp (ef z)
  rw [← hs,← add_vadd,add_comm,add_vadd,eq]

theorem diagram : ∃ k : Diagram P Q H, Function.RightInverse k.path h.σ := by
  obtain ⟨f,cf,ef⟩ := h.transversal
  refine ⟨⟨h.prim₁,h.prim₂,f,cf,?_,?_,h.free cf ef,?_,?_⟩,ef⟩
  · exact fun y => ⟨h.σ y,(h.fibers _ _).mp (ef _)⟩
  · intro x y t e
    simpa only [ef x,ef y] using (h.fibers _ _).mpr ⟨t,e⟩
  · intro x hx
    exact h.left _ (by rw [ef x]; exact hx)
  · intro x hx
    exact h.right _ (by rw [ef x]; exact hx)

#print axioms free
#print axioms diagram
end LocalData
end PC3461.Orbit
end
