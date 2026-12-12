import HopfConjugate

/- In Hopf coordinates the cyclic deck generator has characters
(1,−q). An invertible unitary or antiunitary conjugacy preserves
the unordered pair of characters up to one common change of generator. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Cone
open Global LensTorus Hopf

variable {j : ℝ} {M : Endo} {n m : ℕ} [NeZero n] [NeZero m]

private theorem scalar (h : Unitary M j) (z : ℂ) (p : C) :
    M (z • p) = (if j=1 then z else conj z) • M p := by
  have decomp (a : ℂ) (p : C) : a • p = a.re • p + a.im • mulI p := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    rfl
  rw [decomp,decomp,map_add,map_smul,map_smul,h.complex]
  rcases sq_eq_one_iff.mp h.sign with rfl|rfl
  · simp
  · norm_num

private def root (u : ZMod n) : ℂ := (ZMod.toAddCircle u).toCircle

private theorem root_inj : Function.Injective (root (n := n)) :=
  fun _ _ e => ZMod.toAddCircle_injective n (AddCircle.injective_toCircle one_ne_zero
    (Circle.coe_injective e))

private theorem root_neg (u : ZMod n) : root (-u) = conj (root u) := by
  simp only [root,map_neg,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]

private def gen (q : (ZMod n)ˣ) (k : ZMod n) : deck q :=
  ⟨torsion n (k,k*(q : ZMod n)),(k,k*(q : ZMod n)),rfl,rfl⟩

private theorem element (q : (ZMod n)ˣ) (θ : deck q) : ∃ t, gen q t = θ := by
  obtain ⟨θ,⟨⟨t,u⟩,hu,rfl⟩⟩ := θ
  change u = t * (q : ZMod n) at hu
  subst u
  exact ⟨t,rfl⟩

private theorem phase_eq (q : (ZMod n)ˣ) (k : ZMod n) (p : S3) :
    change (rotateS (gen q k).val p) =
    (root k * (change p).1,root (-(k*q.val)) * (change p).2) := by
  rw [root_neg]
  change (root k * p.val.1,conj (root (k*q.val)*p.val.2)) = _
  rw [map_mul]
  rfl

private def e₁ : S3 := ⟨(1,0),by simp [LensTorus.Sphere]⟩
private def e₂ : S3 := ⟨(0,1),by simp [LensTorus.Sphere]⟩

private theorem positions (h : Unitary M j) :
    ((M (change e₁)).1 ≠ 0 ∧ (M (change e₂)).2 ≠ 0) ∨
    ((M (change e₁)).2 ≠ 0 ∧ (M (change e₂)).1 ≠ 0) := by
  let u := M (change e₁)
  let v := M (change e₂)
  have hu : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra! he
    have eq : u = 0 := Prod.ext he.1 he.2
    have e : normSq u = 1 := (h.length _).trans ((change_norm _).trans e₁.property)
    simp [eq,normSq] at e
  have hv : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! he
    have eq : v = 0 := Prod.ext he.1 he.2
    have e : normSq v = 1 := (h.length _).trans ((change_norm _).trans e₂.property)
    simp [eq,normSq] at e
  have e : herm u v = 0 := by
    apply Complex.ext
    · change dot (M _) (M _) = 0
      rw [h.real]
      simp [dot,herm,change,e₁,e₂]
    · change contact (M _) (M _) = 0
      rw [h.skew]
      simp [contact,herm,change,e₁,e₂]
  unfold herm at e
  by_cases e1 : u.1 = 0
  · have h2 := hu.resolve_left (not_not.mpr e1)
    simp [e1,h2] at e
    exact Or.inr ⟨h2,hv.resolve_right (not_not.mpr e)⟩
  by_cases e2 : v.2 = 0
  · have h1 := hv.resolve_right (not_not.mpr e2)
    simp [e2,e1,h1] at e
  exact Or.inl ⟨e1,e2⟩

private theorem comparison {q w : (ZMod n)ˣ} (h : Unitary M j)
    (existsφ : ∀ θ : deck q, ∃ φ : deck w, ∀ z,
      rotateS φ.val (action M h z) = action M h (rotateS θ.val z)) :
    w = q ∨ w = q⁻¹ := by
  let k : ZMod n := if j=1 then 1 else -1
  obtain ⟨φ,e⟩ := existsφ (gen q k)
  obtain ⟨t,rfl⟩ := element w φ
  have e₁r : change (rotateS (gen q k).val e₁) = root k • change e₁ := by
    rw [phase_eq]
    simp [change,e₁]
  have e₂r : change (rotateS (gen q k).val e₂) = root (-(k*q.val)) • change e₂ := by
    rw [phase_eq]
    simp [change,e₂]
  have eq₁ : (if j=1 then root k else conj (root k)) = root (1 : ZMod n) := by
    by_cases hj : j=1 <;> simp [k,hj,root_neg]
  have eq₂ : (if j=1 then root (-(k*q.val)) else conj (root (-(k*q.val)))) = root (-q.val) := by
    by_cases hj : j=1 <;> simp [k,hj,root_neg]
  have f := congrArg (fun y : S3 => change y) (e e₁)
  have g := congrArg (fun y : S3 => change y) (e e₂)
  simp only [phase_eq w,action_change] at f g
  rw [e₁r,scalar h,eq₁] at f
  rw [e₂r,scalar h,eq₂] at g
  rcases positions h with ⟨hu,hv⟩|⟨hu,hv⟩
  · have ht : t = 1 := root_inj (mul_right_cancel₀ hu (congrArg Prod.fst f))
    have hw : -(t*w.val) = -q.val := root_inj (mul_right_cancel₀ hv (congrArg Prod.snd g))
    exact Or.inl (Units.ext (by simpa [ht] using hw))
  · have ht : t = -q.val := root_inj (mul_right_cancel₀ hv (congrArg Prod.fst g))
    have hw : -(t*w.val) = 1 := root_inj (mul_right_cancel₀ hu (congrArg Prod.snd f))
    refine Or.inr (Units.ext (q.mul_right_inj.mp ?_))
    simpa [ht] using hw

theorem deck_labels {q : (ZMod n)ˣ} {w : (ZMod m)ˣ} (h : Unitary M j)
    (orbits : ∀ z y, orbit q z = orbit q y ↔ orbit w (action M h z) = orbit w (action M h y)) :
    n = m ∧ (HEq w q ∨ HEq w q⁻¹) := by
  obtain ⟨rfl,e⟩ := conjugate (action_cont M h) (action_bijective M h) orbits
  exact ⟨rfl,(comparison h e).imp heq_of_eq heq_of_eq⟩

#print axioms deck_labels
end PC3461.Cone
end
