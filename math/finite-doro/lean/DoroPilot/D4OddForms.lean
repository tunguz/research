import DoroPilot.D4WallDet
import DoroPilot.D4WallRank

/-!
# Symmetric forms in dimensions one and three over finite fields

First find two orthogonal vectors of nonzero norm. If the complement of
the first line is alternating, add the first vector to two vectors of
the complement. A binary form represents one, so two applications of
binary reduction leave the square class in the last diagonal entry.
-/

namespace Doro.D4

open Module LinearMap

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V}

open Polynomial in
private theorem binary_one [Finite F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s t : F, a * s ^ 2 + b * t ^ 2 = 1 := by
  by_cases h : ringChar F = 2
  · obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two h a⁻¹
    exact ⟨s, 0, by simp [pow_two, ← hs, ha]⟩
  let _ := Fintype.ofFinite F
  have hd : (C a * (X ^ 2 - C a⁻¹)).degree = 2 := by
    rw [degree_C_mul ha, degree_X_pow_sub_C two_pos]
    rfl
  have he : (C b * X ^ 2).degree = 2 := by rw [degree_C_mul hb, degree_X_pow]; rfl
  obtain ⟨s, t, e⟩ := FiniteField.exists_root_sum_quadratic hd he
    (FiniteField.odd_card_of_char_ne_two h)
  refine ⟨s, t, ?_⟩
  simp only [eval_mul, eval_sub, eval_C, eval_pow, eval_X, mul_sub, mul_inv_cancel₀ ha] at e
  linear_combination e

private theorem reduce_pair [Finite F] (hs : B.IsSymm) {x y : V}
    (hx : B x x ≠ 0) (hy : B y y ≠ 0) (hxy : B x y = 0) :
    ∃ e f : V, B e e = 1 ∧ B f f ≠ 0 ∧ B e f = 0 := by
  obtain ⟨s, t, h⟩ := binary_one hx hy
  have hyx := hs.eq_iff.mp hxy
  refine ⟨s • x + t • y, (-(B y y * t)) • x + (B x x * s) • y, ?_, ?_, ?_⟩
  · simp [map_add, map_smul, hxy, hyx]
    linear_combination h
  · suffices B ((-(B y y * t)) • x + (B x x * s) • y)
        ((-(B y y * t)) • x + (B x x * s) • y) = B x x * B y y from
      this ▸ mul_ne_zero hx hy
    simp [map_add, map_smul, hxy, hyx]
    linear_combination B x x * B y y * h
  · simp [map_add, map_smul, hxy, hyx]
    ring

variable [FiniteDimensional F V]

private theorem nonzero_norm_three (hn : B.Nondegenerate) (h : finrank F V = 3) :
    ∃ x, B x x ≠ 0 := by
  by_contra! ha
  have skew (x y : V) : B y x = -B x y := by
    have e := ha (x + y)
    simp [map_add, ha] at e
    linear_combination e
  let b := finBasisOfFinrankEq F V h
  apply (BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  rw [Matrix.det_fin_three]
  simp only [BilinForm.toMatrix_apply, ha, skew (b 0) (b 1), skew (b 1) (b 2),
    skew (b 0) (b 2)]
  ring

private theorem perp_data (hs : B.IsSymm) (hn : B.Nondegenerate) {x : V} (hx : B x x ≠ 0) :
    let W := B.orthogonal (F ∙ x)
    (B.restrict W).Nondegenerate ∧ (B.restrict W).IsSymm ∧
      finrank F W = finrank F V - 1 ∧ ∀ y : W, B x y = 0 := by
  have nz : x ≠ 0 := by rintro rfl; simp at hx
  refine ⟨B.restrict_nondegenerate_orthogonal_spanSingleton hn hs.isRefl hx,
    ⟨fun y z => hs.eq y.val z.val⟩, ?_, fun y => y.property x (Submodule.mem_span_singleton_self x)⟩
  rw [BilinForm.finrank_orthogonal hn, finrank_span_singleton nz]

private theorem first_pair (hs : B.IsSymm) (hn : B.Nondegenerate) (h : finrank F V = 3) :
    ∃ x y : V, B x x ≠ 0 ∧ B y y ≠ 0 ∧ B x y = 0 := by
  obtain ⟨x, hx⟩ := nonzero_norm_three hn h
  let W := B.orthogonal (F ∙ x)
  obtain ⟨hw, _, dw, perp⟩ := perp_data hs hn hx
  by_cases hex : ∃ y : W, B y.val y.val ≠ 0
  · obtain ⟨y, hy⟩ := hex
    exact ⟨x, y, hx, hy, perp y⟩
  push Not at hex
  have dim : finrank F W = 2 := by rw [dw, h]
  let _ : Nontrivial W := finrank_pos_iff.mp (by omega : 0 < finrank F W)
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨z, hz⟩ : ∃ z : W, B y.val z.val ≠ 0 := by
    by_contra! he
    exact hy (hw.1 y he)
  let w : W := (-B x x / B y.val z.val) • z
  have ey : B y.val w.val = -B x x := by
    change B y.val ((-B x x / B y.val z.val) • z.val) = _
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]
  have add (u : W) : B (x + u.val) (x + u.val) = B x x := by
    simp [map_add, hex, perp, hs.eq u.val x]
  refine ⟨x + y.val, x + w.val, by rwa [add], by rwa [add], ?_⟩
  simp [map_add, ey, perp, hs.eq y.val x]

private theorem three_diagonal [Finite F] (hs : B.IsSymm) (hn : B.Nondegenerate)
    (h : finrank F V = 3) :
    ∃ x y z : V, B x x = 1 ∧ B y y = 1 ∧ B z z ≠ 0 ∧
      B x y = 0 ∧ B x z = 0 ∧ B y z = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := first_pair hs hn h
  obtain ⟨x, y, hx, hy, hxy⟩ := reduce_pair hs ha hb hab
  let W := B.orthogonal (F ∙ x)
  let C := B.restrict W
  obtain ⟨hw, sw, dw, perp⟩ := perp_data hs hn (hx ▸ one_ne_zero : B x x ≠ 0)
  let u : W := ⟨y, by
    rw [show W = B.orthogonal (F ∙ x) from rfl, BilinForm.orthogonal_span_singleton_eq_toLin_ker]
    exact LinearMap.mem_ker.mpr hxy⟩
  let U := C.orthogonal (F ∙ u)
  obtain ⟨hu, _, du, q⟩ := perp_data sw hw (show C u u ≠ 0 from hy)
  have dim : finrank F U = 1 := by rw [du, dw, h]
  let c := finBasisOfFinrankEq F U dim
  have d := (BilinForm.nondegenerate_iff_det_ne_zero c).mp hu
  rw [Matrix.det_fin_one, BilinForm.toMatrix_apply] at d
  have hv : C (c 0).val (c 0).val ≠ 0 := d
  obtain ⟨v, w, hvv, hww, hvw⟩ := reduce_pair sw (show C u u ≠ 0 from hy) hv (q (c 0))
  exact ⟨x, v, w, hx, hvv, hww, perp v, perp w, hvw⟩

omit [FiniteDimensional F V] in
private theorem triple_basis (hs : B.IsSymm) (h : finrank F V = 3)
    {x y z : V} (hx : B x x = 1) (hy : B y y = 1) (hz : B z z ≠ 0)
    (hxy : B x y = 0) (hxz : B x z = 0) (hyz : B y z = 0) :
    ∃ b : Basis (Fin 3) F V, b 0 = x ∧ b 1 = y ∧ b 2 = z := by
  let v : Fin 3 → V := ![x, y, z]
  have ho : B.iIsOrtho v := by
    rw [BilinForm.iIsOrtho_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp_all only [v, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hs.eq_iff.mp hxy, hs.eq_iff.mp hxz, hs.eq_iff.mp hyz]
  have hd : ∀ i, B (v i) (v i) ≠ 0 := by
    intro i
    fin_cases i <;> simp [v, hx, hy, hz]
  let b := basisOfLinearIndependentOfCardEqFinrank
    (BilinForm.linearIndependent_of_iIsOrtho ho hd) (by simp [h])
  have e : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact ⟨b, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl⟩

omit [FiniteDimensional F V] in
private theorem normalize {z : V} (hz : B z z ≠ 0) (sq : IsSquare (B z z)) :
    ∃ t : F, B (t • z) (t • z) = 1 := by
  obtain ⟨s, hs⟩ := sq
  have hn : s ≠ 0 := by intro e; rw [e, zero_mul] at hs; exact hz hs
  refine ⟨s⁻¹, ?_⟩
  simp [map_smul, hs, hn]

private theorem standard_basis [Finite F] (hs : B.IsSymm) (hn : B.Nondegenerate)
    (sq : SquareDet B) {n : ℕ} (h : finrank F V = n) (hd : n = 1 ∨ n = 3) :
    ∃ b : Basis (Fin n) F V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  rcases hd with rfl | rfl
  · let b := finBasisOfFinrankEq F V h
    have nd := (BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
    have sd := (squareDet_iff_basis B b).mp sq
    rw [Matrix.det_fin_one, BilinForm.toMatrix_apply] at nd sd
    obtain ⟨t, ht⟩ := normalize nd sd
    let v := fun _ : Fin 1 => t • b 0
    have ho : B.iIsOrtho v := by
      rw [BilinForm.iIsOrtho_def]
      exact fun i j hij => (hij (Subsingleton.elim i j)).elim
    have li := BilinForm.linearIndependent_of_iIsOrtho ho (fun _ => ht.trans_ne one_ne_zero)
    refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [h]), ?_⟩
    intro i j
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, ite_eq_left (Subsingleton.elim i j)]
    exact ht
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := three_diagonal hs hn h
    obtain ⟨b, bx, by', bz⟩ := triple_basis hs h hx hy hz hxy hxz hyz
    have sd := (squareDet_iff_basis B b).mp sq
    simp only [Matrix.det_fin_three, BilinForm.toMatrix_apply, bx, by', bz, hx, hy,
      hxy, hxz, hyz, mul_zero, zero_mul, one_mul, add_zero, sub_zero] at sd
    obtain ⟨t, ht⟩ := normalize hz sd
    have hxt : B x (t • z) = 0 := by rw [map_smul, hxz, smul_zero]
    have hyt : B y (t • z) = 0 := by rw [map_smul, hyz, smul_zero]
    obtain ⟨c, cx, cy, cz⟩ := triple_basis hs h hx hy (ht ▸ one_ne_zero : B (t • z) (t • z) ≠ 0)
      hxy hxt hyt
    refine ⟨c, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, cx, cy, cz, hx, hy, ht, hxy, hxt, hyt, hs.eq_iff.mp hxy,
        hs.eq_iff.mp hxt, hs.eq_iff.mp hyt, ↓reduceIte, Fin.reduceEq]

/-- Finite symmetric bilinear forms of rank one or three and square determinant
are isometric when nonsingular and of equal rank, in every characteristic. -/
theorem oddFormClassification (F : Type*) [Field F] [Finite F] : OddFormClassification F := by
  intro U V _ _ _ _ _ _ B C hs ht hn hm hd he sq sr
  obtain ⟨b, hb⟩ := standard_basis hs hn sq rfl hd
  obtain ⟨c, hc⟩ := standard_basis ht hm sr he.symm hd
  let e := b.equiv c (Equiv.refl _)
  have map : C.comp e.toLinearMap e.toLinearMap = B := by
    apply BilinForm.ext_basis b
    intro i j
    change C (e (b i)) (e (b j)) = _
    rw [show e = b.equiv c (Equiv.refl _) from rfl, Basis.equiv_apply, Basis.equiv_apply]
    exact (hc i j).trans (hb i j).symm
  exact ⟨⟨e, fun x y => DFunLike.congr_fun (DFunLike.congr_fun map x) y⟩⟩

end Doro.D4
