import AdSGeometryPair

/- Passage from the tangent statement to connected leaf patches, and
correction of the sign of the angular one-form by the same change of
angular coordinates throughout the patch. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSGeometry

variable {a b : Chart} {s : Set E} {f : E → E}

private theorem segment (h : LeafIso a b s f) (x y : E) (hxy : y-x ∈ V)
    (inc : ∀ t ∈ Icc (0:ℝ) 1, ray x (y-x) t ∈ s) :
    f y - f x ∈ V := by
  have eq (p : E →L[ℝ] ℝ) (hp : ∀ z ∈ V, p z = 0) : p (f y - f x) = 0 := by
    let F := fun t => p (f (ray x (y-x) t))
    have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F 0 t := by
      have dr : HasDerivAt (ray x (y-x)) (y-x) t := by
        simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
      have dh := (h.df (inc t ht)).hasFDerivAt.comp_hasDerivAt t dr
      exact (p.hasFDerivAt.comp_hasDerivAt t dh).congr_deriv (hp _ (h.vert _ (inc t ht) _ hxy))
    obtain ⟨t,_,et⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ))
      (by norm_num : (0:ℝ)<1) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => d t (Ioo_subset_Icc_self ht))
    have ey : ray x (y-x) 1 = y := by simp [ray]
    simpa [F,ey] using et.symm
  exact ⟨eq v (fun _ hz => (memV.mp hz).1),eq r (fun _ hz => (memV.mp hz).2)⟩

/-- Any connected subset of one source leaf maps into a single target
leaf. Convexity of that subset is unnecessary. -/
theorem LeafIso.leaves (h : LeafIso a b s f) {t : Set E} (sub : t ⊆ s)
    (conn : IsPreconnected t) (one : ∀ x ∈ t, ∀ y ∈ t, y-x ∈ V) :
    ∀ x ∈ t, ∀ y ∈ t, f y - f x ∈ V := by
  let base : t → ℝ × ℝ := fun x => (v (f x),r (f x))
  have lc : IsLocallyConstant base := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨ε,he,hs⟩ := Metric.isOpen_iff.mp h.dom _ (sub x.property)
    filter_upwards [(continuous_subtype_val.continuousAt (x := x)).eventually
      (Metric.ball_mem_nhds x.val he)] with y hy
    have inc (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ray x (y.val-x.val) z ∈ s := by
      apply hs
      have hc := convex_ball x.val ε
      have ee : ray x (y.val-x.val) z = (1-z) • x.val + z • y.val := by unfold ray; module
      rw [ee]
      exact hc (Metric.mem_ball_self he) hy (sub_nonneg.mpr hz.2) hz.1 (by ring)
    have hz := segment h x y (one _ x.property _ y.property) inc
    obtain ⟨hv,hr⟩ := memV.mp hz
    exact Prod.ext (sub_eq_zero.mp ((map_sub v _ _).symm.trans hv))
      (sub_eq_zero.mp ((map_sub r _ _).symm.trans hr))
  let := isPreconnected_iff_preconnectedSpace.mp conn
  intro x hx y hy
  have he := lc.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩
  exact ⟨(map_sub v _ _).trans (sub_eq_zero.mpr (congrArg (fun z : ℝ × ℝ => z.1) he)),
    (map_sub r _ _).trans (sub_eq_zero.mpr (congrArg (fun z : ℝ × ℝ => z.2) he))⟩

/-- Apply the same sign to both angular coordinates. -/
def angles (σ : ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E => (x.1,x.2.1,x.2.2.1,σ*x.2.2.2.1,σ*x.2.2.2.2)
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by intro a x; simp [mul_left_comm] }

private theorem angles_e (σ : ℝ) : angles σ e = σ • e := by
  change ((0:ℝ),0,0,σ*1,σ*0) = σ • e
  simp [e]

private theorem angles_v (σ : ℝ) {u : E} (hu : u ∈ V) : angles σ u ∈ V :=
  (memV.mpr (memV.mp hu) : u ∈ V) -- the first two components are unchanged

def X (u : E) := u.2.2.1
def α (u : E) := u.2.2.2.1
def β (u : E) := u.2.2.2.2

/-- The explicit induced metric and warp of a biaxial solution.
Only values in orbit coordinates enter this definition. -/
def Profile (a : Chart) : Prop :=
  ∃ Γ A P ω : ℝ → ℝ, (∀ x, a.G x = Γ (X x)) ∧
    ∀ x, ∀ u ∈ V, ∀ w ∈ V, a.g x u w = X u * X w / A (X x) +
      P (X x) * (α u + ω (X x)*β u) * (α w + ω (X x)*β w) +
      A (X x) / P (X x) * β u * β w

theorem Profile.isometry (h : Profile b) {σ : ℝ} (hσ : σ^2 = 1)
    (x : E) {u w : E} (hu : u ∈ V) (hw : w ∈ V) :
    b.g (angles σ x) (angles σ u) (angles σ w) = b.g x u w := by
  obtain ⟨Γ,A,P,ω,_,g⟩ := h
  rw [g _ _ (angles_v σ hu) _ (angles_v σ hw), g _ _ hu _ hw]
  have xA (z : E) : X (angles σ z) = X z := rfl
  have aA (z : E) : α (angles σ z) = σ*α z := rfl
  have bA (z : E) : β (angles σ z) = σ*β z := rfl
  simp only [xA,aA,bA]
  rcases sq_eq_one_iff.mp hσ with eq | eq <;> rw [eq] <;> ring

private theorem angles_twice {σ : ℝ} (hσ : σ^2 = 1) (x : E) :
    angles σ (angles σ x) = x := by
  change (x.1,x.2.1,x.2.2.1,σ*(σ*α x),σ*(σ*β x)) = x
  rw [← mul_assoc, ← mul_assoc, ← sq, hσ, one_mul, one_mul]
  rfl

private theorem adjusted (hb : Profile b) {σ : ℝ} (hσ : σ^2 = 1) {x : E}
    (hx : Regular b x) {u : E} (hu : u ∈ V) :
    oneForm b (angles σ x) (angles σ u) = -logPart b x u + σ*angular b x u := by
  have met := hb.isometry hσ x eV hu
  rw [angles_e, map_smul, LinearMap.smul_apply, smul_eq_mul] at met
  have hg (z : E) : b.G (angles σ z) = b.G z := by
    obtain ⟨Γ,_,_,_,gw,_⟩ := hb
    rw [gw,gw]
    rfl
  have eq : b.G ∘ angles σ = b.G := funext hg
  have hd : DifferentiableAt ℝ b.G (angles σ (angles σ x)) := by
    rw [angles_twice hσ]
    exact hx.diff
  have der := hd.hasFDerivAt.comp (angles σ x) (angles σ).hasFDerivAt
  rw [eq,angles_twice hσ] at der
  unfold oneForm logPart angular
  rw [hg,der.fderiv,ContinuousLinearMap.comp_apply,angles_twice hσ,← met,
    ← mul_div_assoc,← mul_assoc,← sq,hσ,one_mul]

/-- The chart map followed, if necessary, by simultaneous inversion of
the target angles maps connected pieces of leaves into leaves and pulls
back both the restricted metric and the exact horizon one-form. -/
theorem pair (h : Isometry a b s f) (hs : IsPreconnected s)
    (dense : s ⊆ closure {y ∈ s | Boosts a b f y}) (hb : Profile b) :
    ∃ σ : ℝ, σ^2 = 1 ∧
    let F := angles σ ∘ f
    (∀ t ⊆ s, IsPreconnected t → (∀ x ∈ t, ∀ y ∈ t, y-x ∈ V) →
      ∀ x ∈ t, ∀ y ∈ t, F y - F x ∈ V) ∧
    ∀ x ∈ s, ∀ u ∈ V, D F x u ∈ V ∧
      (∀ w ∈ V, a.g x u w = b.g (F x) (D F x u) (D F x w)) ∧
      oneForm a x u = oneForm b (F x) (D F x u) := by
  obtain ⟨σ,sgn,res⟩ := recover h hs dense
  refine ⟨σ,sgn,?_⟩
  intro F
  constructor
  · intro t sub conn one x hx y hy
    change angles σ (f y) - angles σ (f x) ∈ V
    rw [← map_sub]
    exact angles_v σ ((of_dense h dense).leaves sub conn one x hx y hy)
  intro x hx u hu
  have der (w : E) : D F x w = angles σ (D f x w) := by
    have he := ((angles σ).hasFDerivAt.comp x (h.df hx).hasFDerivAt).fderiv
    unfold D F
    rw [he]
    rfl
  obtain ⟨mem,met,form⟩ := res x hx u hu
  rw [der u]
  refine ⟨angles_v σ mem, ?_, ?_⟩
  · intro w hw
    rw [met w hw, der w]
    exact (hb.isometry sgn (f x) mem (res x hx w hw).1).symm
  · exact form.trans (adjusted hb sgn (h.tgt x hx) mem).symm

#print axioms LeafIso.leaves
#print axioms Profile.isometry
#print axioms pair
end PC3461.AdSGeometry
end
