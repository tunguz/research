import EvansCutoffGenerator

/-! Exclude a gauge generator even locally on an arbitrary horizon collar.
Restrict the collar to t < 5/12, where the cutoff field has zero mixed
and radial entries. The corresponding Lie equations force the two
radial gauge identities used in the angular averaging argument. -/
open Set Matrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol

theorem compact_inner (s : Rate) {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : μ ∈ Ioo (-1:ℝ) 1) (hy : t ≤ 5/12) :
    (compactPoint s ht hm).r ≤ 1 := by
  have hp := (compactPoint s ht hm).hr
  have he := (compactPoint_t s ht hm).le.trans hy
  rw [div_le_iff₀ (by positivity)] at he
  linarith

theorem cutoff_no_generator {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g)
    {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (F : Geometry.Generator d) :
    ¬ F.generates s (cutoffField s a b g) := by
  intro hg
  let δ := min d (5/12)
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min hd.1 (by norm_num),(min_le_left _ _).trans hd.2⟩
  have sub {t : ℝ} (ht : t ∈ Ioo (0:ℝ) δ) : t ∈ Ioo (0:ℝ) d :=
    ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have eqn (t : ℝ) (ht : t ∈ Ioo (0:ℝ) δ) (τ μ : ℝ) (hm : μ ∈ Ioo (-1:ℝ) 1)
      (A : Geometry.Angles) (i j : Idx) :
      let p := compactPoint s (show t ∈ Ioo (0:ℝ) 1 from ⟨ht.1,ht.2.trans_le hδ.2⟩) hm
      F.coordinateLie t τ μ A i j = Geometry.toLog p.r (joinedField s a b g τ p) i j := by
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hδ.2⟩
    have hy := compact_inner s ht' hm (ht.2.le.trans (min_le_right _ _))
    have hh := hg t (sub ht) ht' τ μ hm A i j
    dsimp only at hh
    rw [cutoff_inner s a b g τ (compactPoint s ht' hm) rfl hy] at hh
    exact hh
  have zero (t : ℝ) (ht : t ∈ Ioo (0:ℝ) δ) (τ μ : ℝ) (hm : μ ∈ Ioo (-1:ℝ) 1)
      (A : Geometry.Angles) (j : Idx) : F.coordinateLie t τ μ A 4 j = 0 := by
    rw [eqn t ht τ μ hm A 4 j,Geometry.toLog,joined_harmonic,
      (Polar.radial_zero _ _ _ _ _).2,mul_zero]
  let V : Geometry.Vector δ :=
    { U := F.X 4
      V := fun i => F.X i.castSucc
      dU := F.dX 4
      dV := fun i => F.dX i.castSucc
      hu := fun _ ht τ μ hm => F.radial _ (sub ht) τ μ hm 4
      hv := fun _ ht τ μ hm i => F.radial _ (sub ht) τ μ hm i.castSucc
      uu := by
        intro t ht τ μ hm A
        rw [← F.coord_uu]
        exact zero t ht τ μ hm A 4
      ui := by
        intro t ht τ μ hm i A
        rw [← F.coord_ui (ht.2.trans_le hδ.2)]
        exact zero t ht τ μ hm A i.castSucc }
  apply joinedField_no_vector h.matched h.inner_ne hδ V
  intro t ht τ μ hm i j hi _ A
  have hh := eqn t ht τ μ hm A i.castSucc j.castSucc
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hδ.2⟩
  have hi' : i.castSucc ≠ (4:Idx) := by fin_cases i <;> decide
  have hj' : j.castSucc ≠ (4:Idx) := by fin_cases j <;> decide
  have hp := (compactPoint s ht' hm).hr
  dsimp only at hh
  rw [F.coord_ij ht'.2 τ μ A hi, Geometry.scaleX_eq s ht' hm,
    Geometry.toLog,ite_eq_right hi',ite_eq_right hj',one_mul,one_mul] at hh
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact hh

#print axioms compact_inner
#print axioms cutoff_no_generator
end PC3461.Evans.Symbol
