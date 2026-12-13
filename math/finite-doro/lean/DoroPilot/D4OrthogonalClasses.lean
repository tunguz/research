import DoroPilot.D4OrthogonalReflection
import DoroPilot.D4RecognitionClasses
import DoroPilot.D4Center

/-!
# Transfer from orthogonal involutions to the graph coset

Only ordinary matrix involutions in the coset of a norm-one symmetry are
needed. We identify a matrix with its negative when comparing two classes.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private abbrev project (F : Type*) [Field F] := QuotientGroup.mk' (scalarSubgroup F)

private theorem scalar_neg_sq (g : elementary F) (h : ∀ v, g.val v = -v) :
    g*g = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  change g.val (g.val v) = v
  rw [h, h, neg_neg]

private theorem commutes_roots_of_projectively_central (x : elementary F)
    (h : project F x ∈ Subgroup.center (Projective F)) (n : Node) (o : Bool) (t : F) :
    Commute (pinRoot n o t) x := by
  have factor (g : elementary F) : ∃ z ∈ Subgroup.center (elementary F), g*x = z*(x*g) := by
    refine ⟨g*x / (x*g), ?_, (div_mul_cancel _ _).symm⟩
    rw [center_eq_scalarSubgroup]
    apply QuotientGroup.eq_iff_div_mem.mp
    change project F (g*x) = project F (x*g)
    rw [map_mul, map_mul, Subgroup.mem_center_iff.mp h]
  by_cases htwo : (2 : F) = 0
  · obtain ⟨z,hz,e⟩ := factor (pinRoot n o t)
    have hz1 : z = 1 := by
      rcases (mem_center_iff_scalar z).mp hz with a | a
      · exact a
      · exact a.trans ((negIdentity_eq_one_iff F).mpr htwo)
    rw [hz1, one_mul] at e
    exact e
  · let : NeZero (2 : F) := ⟨htwo⟩
    let g := pinRoot n o (t / 2)
    have sq : pinRoot n o t = g*g := by
      apply Subtype.ext
      apply Equiv.ext
      intro v
      let i := (pinPair n o).1
      let j := (pinPair n o).2
      exact ((step_add i j (t / 2) (t / 2) v).trans (by rw [add_halves]; rfl)).symm
    obtain ⟨z,hz,e⟩ := factor g
    have zsq : z*z = 1 := by
      rcases (mem_center_iff_scalar z).mp hz with rfl | rfl
      · exact one_mul _
      · exact scalar_neg_sq _ negIdentity_apply
    rw [sq]
    unfold Commute SemiconjBy
    rw [mul_assoc g, e, ← mul_assoc, Subgroup.mem_center_iff.mp hz, mul_assoc,
      ← mul_assoc g x, e]
    calc
      _ = (z*z) * (x*(g*g)) := by group
      _ = _ := by rw [zsq, one_mul]

/-- The projective elementary orthogonal group has trivial center. -/
theorem projective_center_eq_bot (F : Type*) [Field F] :
    Subgroup.center (Projective F) = ⊥ := by
  apply bot_unique
  intro a ha
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup F) a
  change project F x = 1
  apply (QuotientGroup.eq_one_iff x).mpr
  rw [← center_eq_scalarSubgroup]
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hy : y ∈ Subgroup.closure {g : elementary F | ∃ n o t, g = pinRoot n o t} :=
    by rw [closure_pinRoots]; exact Subgroup.mem_top _
  change Commute y x
  induction hy using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨n,o,t,rfl⟩ := h
    exact commutes_roots_of_projectively_central x ha n o t
  | one => exact Commute.one_left _
  | mul _ _ _ _ hp hq => exact hp.mul_left hq
  | inv _ _ hp => exact hp.inv_left

/-- Conjugacy of two elements in the reflection coset by the elementary
orthogonal group, allowing multiplication by the scalar sign. -/
def SignedConjugate (x y : elementary F) : Prop :=
  ∃ g : elementary F, ∃ z : elementary F, (z = 1 ∨ z = negIdentity F) ∧
    g.val * (x.val * signedSwap F) * g.val⁻¹ = z.val * (y.val * signedSwap F)

/-- At most two involution classes up to signs in the reflection coset of
the elementary orthogonal group. -/
def OrthogonalClasses (F : Type*) [Field F] : Prop :=
  ∀ x y z : elementary F,
    (x.val * signedSwap F)^2 = 1 → (y.val * signedSwap F)^2 = 1 →
    (z.val * signedSwap F)^2 = 1 →
    SignedConjugate x y ∨ SignedConjugate x z ∨ SignedConjugate y z

private noncomputable abbrev twist (x : elementary F) :=
  MulAut.conj (project F x) * graphReflection F

theorem SignedConjugate.inner {x y : elementary F} (h : SignedConjugate x y) :
    InnerConjugate (MulAut.conj (QuotientGroup.mk' (scalarSubgroup F) x) * graphReflection F)
      (MulAut.conj (QuotientGroup.mk' (scalarSubgroup F) y) * graphReflection F) := by
  change InnerConjugate (twist x) (twist y)
  obtain ⟨g,z,hz,e⟩ := h
  obtain ⟨k,hk,ek⟩ := graphReflection_lift g⁻¹
  have m : g*x*k = z*y := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, hk, Subgroup.coe_inv]
    apply mul_right_cancel (b := signedSwap F)
    rw [mul_assoc z.val, ← e]
    group
  have pz : project F z = 1 := by
    apply (QuotientGroup.eq_one_iff z).mpr
    rw [← center_eq_scalarSubgroup]
    exact (mem_center_iff_scalar z).mpr hz
  have eq := congrArg (project F) m
  change project F k = graphReflection F (project F g⁻¹) at ek
  rw [map_mul, map_mul, map_mul, pz, one_mul, ek, map_inv] at eq
  refine ⟨project F g, ?_⟩
  unfold twist
  rw [← map_inv, mul_assoc, mul_assoc (MulAut.conj (project F x)), conj_through]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, eq]

private theorem lift_square (hn : (2 : F) ≠ 0 →
      ∀ x : elementary F, (x.val * signedSwap F)^2 ≠ (negIdentity F).val)
    (x : elementary F) (h : twist x * twist x = 1) : (x.val * signedSwap F)^2 = 1 := by
  obtain ⟨y,hy,ey⟩ := graphReflection_lift x
  have hs : graphReflection F * graphReflection F = 1 := (graphFrame F).σ_sq
  have p : MulAut.conj (project F (x*y)) = 1 := by
    rw [map_mul, map_mul]
    change project F y = graphReflection F (project F x) at ey
    unfold twist at h
    rw [mul_assoc, ← mul_assoc (graphReflection F), conj_through, mul_assoc _ (graphReflection F),
      hs, mul_one] at h
    rw [ey]
    exact h
  have cen : project F (x*y) ∈ Subgroup.center (Projective F) := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    have e : project F (x*y) * a * (project F (x*y))⁻¹ = a := DFunLike.congr_fun p a
    exact (mul_inv_eq_iff_eq_mul.mp e).symm
  rw [projective_center_eq_bot] at cen
  have k : x*y ∈ scalarSubgroup F := (QuotientGroup.eq_one_iff _).mp cen
  rw [← center_eq_scalarSubgroup] at k
  have sq : (x.val * signedSwap F)^2 = (x*y).val := by
    rw [Subgroup.coe_mul, hy, signedSwap_inv, pow_two, mul_assoc, mul_assoc]
  rcases (mem_center_iff_scalar _).mp k with e | e
  · rw [sq, e]; rfl
  · rw [e] at sq
    by_cases htwo : (2 : F) = 0
    · rw [sq, (negIdentity_eq_one_iff F).mpr htwo]; rfl
    exact (hn htwo x sq).elim

/-- The two-class bound for matrices implies the corresponding bound on
inner classes of automorphisms in the pinned graph coset. -/
theorem atMostTwo_of_orthogonal (hn : (2 : F) ≠ 0 →
      ∀ x : elementary F, (x.val * signedSwap F)^2 ≠ (negIdentity F).val)
    (ho : OrthogonalClasses F) : AtMostTwoClasses (graphReflection F) := by
  rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ha hb hc
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup F) a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup F) b
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup F) c
  exact (ho x y z (lift_square hn x ha) (lift_square hn y hb) (lift_square hn z hc)).imp
    SignedConjugate.inner (Or.imp SignedConjugate.inner SignedConjugate.inner)

end Doro.D4
