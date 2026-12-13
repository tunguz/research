import DoroPilot.HallRecognition

/-! # Recovering the split-extension recognition statement

In the semidirect product an appropriate product of two differently colored
reflections is exactly (x⁻¹σ(x), ρ). Cubing recovers the triality norm. The
generating class forces the action to be nontrivial, so ordinary recognition
applies, and then the two split extensions are isomorphic.
-/

namespace Doro
open SemidirectProduct

local notation "SymThree" => Equiv.Perm (Fin 3)

namespace HallTriality

variable {B : Type} [Group B] (φ : SymThree →* MulAut B)
local notation "G" => B ⋊[φ] SymThree
local notation "δ" => (inr s3PermFrame.σ : G)
local notation "Ω" => Set.range (rc δ)

/-- Hall's cross-color condition gives the automorphism triality laws.
The second reflection is conjugated by the *inverse* rotation so the
resulting product projects to ρ in the left-action semidirect product. -/
theorem action_of_recognizable (H : IsRecognizable Ω (rightHom : G →* SymThree)) :
    AutomorphismTriality (φ s3PermFrame.ρ) (φ s3PermFrame.σ) := by
  constructor
  · intro x
    have h := congrArg φ s3PermFrame.ρ_cube
    rw [map_mul, map_mul, map_one] at h
    exact DFunLike.congr_fun h x
  · intro x
    have h := congrArg φ s3PermFrame.σ_sq
    rw [map_mul, map_one] at h
    exact DFunLike.congr_fun h x
  · intro x
    have h : s3PermFrame.σ * s3PermFrame.ρ * (s3PermFrame.σ * s3PermFrame.ρ) = 1 := by decide
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_one] at hh
    exact DFunLike.congr_fun hh x
  · intro x
    let u := rc δ (inl x)
    let v := rc δ (inr s3PermFrame.ρ⁻¹)
    let m := x⁻¹ * φ s3PermFrame.σ x
    have hu : u.right = s3PermFrame.σ := by simp [u, rc]
    have hv : v.right = rc s3PermFrame.σ s3PermFrame.ρ⁻¹ := rfl
    have hne : rightHom u ≠ rightHom v := by
      change u.right ≠ v.right
      rw [hu, hv]
      decide
    have ho := H.crossColor u ⟨inl x,rfl⟩ v ⟨inr s3PermFrame.ρ⁻¹,rfl⟩ hne
    have e : u * v = (⟨m, s3PermFrame.ρ⟩ : G) := by
      apply SemidirectProduct.ext
      · simp [u, v, rc, m]
      · rw [mul_right, hu, hv]
        change _ = s3PermFrame.ρ
        decide
    have hpow : (u*v)^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho)
    rw [e, pow_succ, pow_two] at hpow
    have h := congrArg SemidirectProduct.left hpow
    simpa only [mul_left, mul_right, map_mul φ, MulAut.mul_apply, one_left] using h

/-- The reflection cannot centralize the base: its conjugacy class generates. -/
theorem moving_of_recognizable [Nontrivial B]
    (H : IsRecognizable Ω (rightHom : G →* SymThree)) :
    ∃ x, φ s3PermFrame.ρ x ≠ x ∨ φ s3PermFrame.σ x ≠ x := by
  by_contra! hall
  have hs : φ s3PermFrame.σ = 1 := MulEquiv.ext (fun x => (hall x).2)
  have ht : (⊤ : Subgroup G) ≤ (inr : SymThree →* G).range := by
    rw [← H.generates, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    refine ⟨rc s3PermFrame.σ g.right, ?_⟩
    apply SemidirectProduct.ext
    · simp [rc, hs]
    · rfl
  obtain ⟨x, hx⟩ := exists_ne (1 : B)
  obtain ⟨q, hq⟩ := ht (Subgroup.mem_top (inl x))
  exact hx (congrArg SemidirectProduct.left hq).symm

end HallTriality

private theorem intertwine_graph {B F : Type} [Group B] [Field F]
    (φ : SymThree →* MulAut B) (j : D4.Projective F ≃* B)
    (hr : ∀ n o t, φ s3PermFrame.ρ (j (D4.projectivePin n o t)) =
      j (D4.projectivePin n.rotate o t))
    (hs : ∀ n o t, φ s3PermFrame.σ (j (D4.projectivePin n o t)) =
      j (D4.projectivePin n.swap o t)) :
    ∀ g, (D4.diagramHom F g).trans j = j.trans (φ g) := by
  let ψ := (MulAut.congr j.symm).toMonoidHom.comp φ
  have hρ : D4.diagramHom F s3PermFrame.ρ = ψ s3PermFrame.ρ := by
    apply D4.projectiveAut_ext
    intro n o t
    change D4.graphRotation F _ = j.symm (φ s3PermFrame.ρ (j _))
    rw [D4.graphRotation_pin, hr, j.symm_apply_apply]
  have hσ : D4.diagramHom F s3PermFrame.σ = ψ s3PermFrame.σ := by
    apply D4.projectiveAut_ext
    intro n o t
    change D4.graphReflection F _ = j.symm (φ s3PermFrame.σ (j _))
    rw [D4.graphReflection_pin, hs, j.symm_apply_apply]
  have h : D4.diagramHom F = ψ := by
    apply MonoidHom.eq_of_eqOn_dense (s := {s3PermFrame.ρ, s3PermFrame.σ})
    · exact top_unique (fun g _ => (mem_closure_iff_mem_S3elts _).mpr (s3Perm_mem_S3elts g))
    · rintro _ (rfl | hg)
      · exact hρ
      · exact (Set.mem_singleton_iff.mp hg) ▸ hσ
  intro g
  rw [h]
  exact MulEquiv.ext (fun x => j.apply_symm_apply (φ g (j x)))

/-- Recognition of the automorphism subgroup implies the split-extension
form of Hall's Theorem 3.4, preserving both the base and the complement. -/
theorem hallLiebeckRecognition_of_liebeck (h : LiebeckRecognition) : HallLiebeckRecognition := by
  intro B _ φ G D C H _
  let _ := H.finite
  let j₀ : B ≃* (rightHom : G →* SymThree).ker :=
    (MonoidHom.ofInjective (inl_injective (φ := φ))).trans
      (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)
  let _ := H.kernelSimple
  let _ : IsSimpleGroup B := j₀.isSimpleGroup
  let _ : Finite B := Finite.of_injective j₀ j₀.injective
  have hn : ¬ IsMulCommutative B := by
    intro hc
    apply H.kernelNonabelian
    apply isMulCommutative_iff.mpr
    intro x y
    apply j₀.symm.injective
    rw [map_mul, map_mul, mul_comm']
  obtain ⟨F, _, _, j, hr, hs⟩ := pinned_graph_of_recognition h B _ _ hn
    (HallTriality.action_of_recognizable φ H) (HallTriality.moving_of_recognizable φ H)
  let e : (D4.Projective F ⋊[D4.diagramHom F] SymThree) ≃* G :=
    SemidirectProduct.congr j (MulEquiv.refl _) (intertwine_graph φ j hr hs)
  have hl (x : D4.Projective F) : e (inl x) = inl (j x) := rfl
  have hc (g : SymThree) : e (inr g) = inr g := SemidirectProduct.ext j.map_one rfl
  refine ⟨F, inferInstance, inferInstance, e, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨j x, (hl x).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := j.surjective y
      exact ⟨_, ⟨x, rfl⟩, hl x⟩
  · apply le_antisymm
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hc g).symm⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, hc g⟩

theorem hallLiebeckRecognition_iff_liebeck : HallLiebeckRecognition ↔ LiebeckRecognition :=
  ⟨liebeckRecognition_of_hall, hallLiebeckRecognition_of_liebeck⟩

end Doro
