import DoroPilot.D4FieldPins

/-!
# The outer automorphism calculation for triality

Outside split D₄ the quotient by inner-diagonal automorphisms is abelian.
For D₄, the outer group is the product of field automorphisms with S₃ or S₄.
We use its projection to the diagram group, with the diagonal kernel of exponent
two on which the diagram rotation has no nonidentity fixed point.
-/

namespace Doro

variable {B : Type*} [Group B]

/-- Transport the norm identity as well as the three automorphism relations. -/
theorem AutomorphismTriality.transport {C : Type*} [Group C] {r s : MulAut B}
    (T : AutomorphismTriality r s) (e : C ≃* B) :
    AutomorphismTriality ((e.trans r).trans e.symm) ((e.trans s).trans e.symm) := by
  let a := (e.trans r).trans e.symm
  let b := (e.trans s).trans e.symm
  have ea x : e (a x) = r (e x) := e.apply_symm_apply _
  have eb x : e (b x) = s (e x) := e.apply_symm_apply _
  change AutomorphismTriality a b
  constructor
  · intro x; apply e.injective; simpa only [ea] using T.cube (e x)
  · intro x; apply e.injective; simpa only [eb] using T.square (e x)
  · intro x; apply e.injective; simpa only [ea, eb] using T.dihedral (e x)
  · intro x; apply e.injective
    simpa only [map_mul, map_inv, map_one, ea, eb] using T.norm (e x)

/-- Every abelian quotient of the automorphism group kills the rotation. -/
theorem AutomorphismTriality.abelian_image {r s : MulAut B} (T : AutomorphismTriality r s)
    {A : Type*} [Group A] (f : MulAut B →* A) (hc : Commute (f r) (f s)) : f r = 1 := by
  have cu : r*r*r = 1 := MulEquiv.ext T.cube
  have sq : s*s = 1 := MulEquiv.ext T.square
  have di : (s*r)*(s*r) = 1 := MulEquiv.ext T.dihedral
  have eq : (f r)*(f r) = 1 := by
    have h := congrArg f di
    rw [map_mul, map_mul, map_one, mul_assoc, ← mul_assoc (f r), hc.eq,
      mul_assoc (f s) (f r), ← mul_assoc, ← map_mul, sq, map_one, one_mul] at h
    exact h
  simpa only [map_mul, eq, one_mul, map_one] using congrArg f cu

namespace D4

local notation "SymThree" => Equiv.Perm (Fin 3)

/-- The standard outer-group data, given by quotient maps. The field factor
commutes with the diagram group modulo inner automorphisms. The joint kernel
of field and diagram projections in the outer group is the diagonal group. -/
structure OuterData (F : Type) [Field F] (Φ : Subgroup (MulAut (Projective F))) where
  Out : Type
  [outGroup : Group Out]
  π : MulAut (Projective F) →* Out
  onto : Function.Surjective π
  kernel : π.ker = (MulAut.conj : Projective F →* _).range
  diagram : Out →* SymThree
  fieldMap : Out →* Φ
  field_action : ∀ f ∈ Φ, FieldAction f
  graph_section : ∀ p, diagram (π (diagramHom F p)) = p
  graph_field : ∀ p, fieldMap (π (diagramHom F p)) = 1
  field_section : ∀ f : Φ, fieldMap (π f.val) = f
  field_diagram : ∀ f : Φ, diagram (π f.val) = 1
  diagonal_sq : ∀ x, diagram x = 1 → fieldMap x = 1 → x*x = 1
  diagonal_fixed : ∀ x, diagram x = 1 → fieldMap x = 1 →
    Commute x (π (graphRotation F)) → x = 1

attribute [instance] OuterData.outGroup

/-- In an extension by a diagonal group of exponent two, a lift of the
rotation of order three can be conjugated to the chosen graph rotation. -/
private theorem correct_rotation {G : Type*} [Group G] (x a : G)
    (hx : x*x*x = 1) (ha : a*a*a = 1) (hd : (x*a⁻¹)*(x*a⁻¹) = 1) :
    let d := a * (x*a⁻¹) * a⁻¹
    x*d = d*a := by
  have xi : x*x = x⁻¹ := eq_inv_of_mul_eq_one_left hx
  have ai : a*a = a⁻¹ := eq_inv_of_mul_eq_one_left ha
  have h : x*a⁻¹*x = a := by
    apply mul_right_cancel (b := a⁻¹)
    rw [mul_inv_cancel, mul_assoc (x*a⁻¹), hd]
  have l : x*a⁻¹ = a*x⁻¹ := by
    calc
      _ = (x*a⁻¹*x)*x⁻¹ := by group
      _ = _ := by rw [h]
  have u : a⁻¹*x = x⁻¹*a := by
    calc
      a⁻¹*x = x⁻¹ * (x*a⁻¹*x) := by group
      _ = x⁻¹*a := by rw [h]
  have ai' : a⁻¹*a⁻¹ = a := by rw [← mul_inv_rev, ai, inv_inv]
  have xi' : x⁻¹*x⁻¹ = x := by rw [← mul_inv_rev, xi, inv_inv]
  dsimp
  calc
    _ = x*a*x*a := by simp only [mul_assoc, ai']
    _ = (x*a⁻¹)*(a⁻¹*x)*a := by rw [mul_assoc x a⁻¹, ← mul_assoc a⁻¹, ai']; group
    _ = a*x*(a*a) := by rw [l, u, ← mul_assoc, mul_assoc a x⁻¹, xi']; group
    _ = _ := by rw [ai]; group

private theorem symThree_align : ∀ a b : SymThree, a*a*a = 1 → a ≠ 1 →
    b*b = 1 → b*a*(b*a) = 1 →
    ∃ d : SymThree, d⁻¹*a*d = s3PermFrame.ρ ∧ d⁻¹*b*d = s3PermFrame.σ := by
  intro x y
  have hx := s3Perm_mem_S3elts x
  have hy := s3Perm_mem_S3elts y
  simp only [S3elts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

variable {F : Type} [Field F] {Φ : Subgroup (MulAut (Projective F))}

namespace OuterData

variable (D : OuterData F Φ)

private theorem strip_inner {x y : MulAut (Projective F)} (h : D.π x = D.π y) :
    ∃ g, x = MulAut.conj g * y := by
  have hd : x*y⁻¹ ∈ D.π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  rw [D.kernel] at hd
  obtain ⟨g, hg⟩ := hd
  exact ⟨g, by rw [hg]; group⟩

/-- Every standard graph-field involution inverts the pinned rotation.
The same computation works for an arbitrary field component. -/
theorem graph_field_inverts (f : MulAut (Projective F)) (hf : FieldAction f) :
    (graphReflection F * f) * graphRotation F * (graphReflection F * f)⁻¹ =
      (graphRotation F)⁻¹ := by
  have h : s3PermFrame.σ * s3PermFrame.ρ * s3PermFrame.σ⁻¹ = s3PermFrame.ρ⁻¹ := by decide
  calc
    _ = graphReflection F * (f * graphRotation F) * f⁻¹ * (graphReflection F)⁻¹ := by group
    _ = graphReflection F * graphRotation F * (graphReflection F)⁻¹ := by
      rw [(field_commute_rotation f hf).eq]; group
    _ = _ := by
      simpa only [map_mul, map_inv, diagramHom_rotate, diagramHom_swap] using
        congrArg (diagramHom F) h

private theorem align_reflection (b : D.Out)
    (hs : D.diagram b = s3PermFrame.σ)
    (hi : b * D.π (graphRotation F) * b⁻¹ = (D.π (graphRotation F))⁻¹) :
    ∃ f : Φ, b = D.π (graphReflection F) * D.π f.val := by
  let a := D.π (graphRotation F)
  let t := D.π (graphReflection F)
  let f := D.fieldMap b
  let u := t * D.π f.val
  have hue : u * a * u⁻¹ = a⁻¹ := by
    simpa only [map_mul, map_inv] using
      congrArg D.π (graph_field_inverts f.val (D.field_action _ f.property))
  have hc : Commute (u⁻¹ * b) a := by
    change u⁻¹ * b * a = a * (u⁻¹ * b)
    have e : b*a*b⁻¹ = u*a*u⁻¹ := hi.trans hue.symm
    calc
      _ = u⁻¹ * (b*a*b⁻¹) * b := by group
      _ = _ := by rw [e]; group
  have dt : D.diagram t = s3PermFrame.σ := D.graph_section s3PermFrame.σ
  have ft : D.fieldMap t = 1 := D.graph_field s3PermFrame.σ
  have eq := D.diagonal_fixed (u⁻¹ * b)
    (by simp only [u, map_mul, map_inv, dt, D.field_diagram, hs, mul_one, inv_mul_cancel])
    (by simp only [u, map_mul, map_inv, ft, D.field_section, one_mul, f, inv_mul_cancel]) hc
  exact ⟨f, (inv_mul_eq_one.mp eq).symm⟩

/-- Normalize the two outer images. A field component can survive only on the reflection. -/
theorem normalize [Finite F] (D : OuterData F Φ) {r s : MulAut (Projective F)} (T : AutomorphismTriality r s)
    (hr : r ∉ (MulAut.conj : Projective F →* _).range) :
    ∃ d : MulAut (Projective F),
      (∃ g, (d.trans r).trans d.symm = MulAut.conj g * graphRotation F) ∧
      (∃ g, ∃ f ∈ Φ, (d.trans s).trans d.symm = MulAut.conj g * graphReflection F * f) := by
  let p := D.diagram.comp D.π
  have cu : r*r*r = 1 := MulEquiv.ext T.cube
  have sq : s*s = 1 := MulEquiv.ext T.square
  have di : s*r*(s*r) = 1 := MulEquiv.ext T.dihedral
  have fr : D.fieldMap (D.π r) = 1 :=
    T.abelian_image (D.fieldMap.comp D.π) (by
      have h (u v : Φ) : Commute u v :=
        Subtype.ext (field_commute _ _ (D.field_action _ u.property) (D.field_action _ v.property)).eq
      exact h _ _)
  have nz : p r ≠ 1 := by
    intro h
    have pair := D.diagonal_sq _ h fr
    have i : D.π r = 1 := by simpa only [map_mul, pair, one_mul, map_one] using congrArg D.π cu
    exact hr (D.kernel ▸ (show r ∈ D.π.ker from i))
  obtain ⟨w, hw, hw'⟩ := symThree_align (p r) (p s)
    (by simpa only [map_mul, map_one] using congrArg p cu) nz
    (by simpa only [map_mul, map_one] using congrArg p sq)
    (by simpa only [map_mul, map_one] using congrArg p di)
  let j := D.π (diagramHom F w)
  let x := j⁻¹ * D.π r * j
  let a := D.π (graphRotation F)
  have dx : D.diagram x = s3PermFrame.ρ := by
    simpa only [x, j, map_mul, map_inv, D.graph_section, p, MonoidHom.comp_apply] using hw
  have da : D.diagram a = s3PermFrame.ρ := D.graph_section s3PermFrame.ρ
  have fa : D.fieldMap a = 1 := D.graph_field s3PermFrame.ρ
  have fx : D.fieldMap x = 1 := by simp [x, fr]
  have x3 : x*x*x = 1 := by
    calc
      _ = j⁻¹ * D.π (r*r*r) * j := by simp only [x, map_mul]; group
      _ = _ := by rw [cu, map_one]; group
  have a3 : a*a*a = 1 := by
    have h : graphRotation F * graphRotation F * graphRotation F = 1 := (graphFrame F).ρ_cube
    simpa only [map_mul, map_one] using congrArg D.π h
  have ds := D.diagonal_sq (x*a⁻¹) (by simp [dx, da]) (by simp [fx, fa])
  let k := a * (x*a⁻¹) * a⁻¹
  have hk : x*k = k*a := correct_rotation x a x3 a3 ds
  have dk : D.diagram k = 1 := by simp [k, dx, da]
  obtain ⟨d, hd⟩ := D.onto (j*k)
  let r' := d⁻¹*r*d
  let s' := d⁻¹*s*d
  have hrot : D.π r' = a := by
    calc
      _ = k⁻¹ * (x*k) := by simp only [r', map_mul, map_inv, hd, x]; group
      _ = a := by rw [hk]; group
  have hsw : D.diagram (D.π s') = s3PermFrame.σ := by
    simp only [s', map_mul, map_inv, hd, dk, mul_one]
    simpa only [j, D.graph_section, p, MonoidHom.comp_apply] using hw'
  have hi : s' * r' * s'⁻¹ = r'⁻¹ := by
    have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right sq
    have h : s*r*s = r⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_assoc (s*r) s]; exact di)
    calc
      _ = d⁻¹*(s*r*s⁻¹)*d := by unfold s' r'; group
      _ = _ := by rw [hs,h]; unfold r'; group
  have hconj : D.π s' * a * (D.π s')⁻¹ = a⁻¹ := by
    simpa only [map_mul, map_inv, hrot] using congrArg D.π hi
  obtain ⟨f, hf⟩ := D.align_reflection _ hsw hconj
  obtain ⟨g,hg⟩ := D.strip_inner (x := s') (y := graphReflection F * f.val) (hf.trans (map_mul D.π _ _).symm)
  refine ⟨d, D.strip_inner hrot, g, f.val, f.property, ?_⟩
  exact hg.trans (mul_assoc ..).symm

end OuterData
end D4
end Doro
