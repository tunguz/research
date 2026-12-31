import Turns.ReversalMixedMatchSum

/-!
# The mixed chart at the actual match
-/

noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles Projection Decay.PoleGroup PowerSeries Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {c : ℚ} {x : RepeatScaled c K} {P Q : integers K}

private theorem isolated
    (D : SectorSeries (integers K).subtype residue unit_lift x.M x.B Multi)
    (hw : D.w = mass x x.E)
    {ξ : ClosedResidue K} (hξ : ξ ≠ 0) {b : K} (hb : b ≠ 0)
    {f : Multi → PowerSeries (integers K)}
    (hf : ∀ i, f i ∈ (ofResidue residue unit_lift hξ).split.ambient)
    (he : ∀ i n, component (integers K).subtype residue unit_lift hξ n (D.z i) =
        b * component (integers K).subtype residue unit_lift hξ n (f i))
    (j : ℕ) :
    HasSum (fun i => mass x x.E i * (integers K).subtype
      (coeff j ((ofResidue residue unit_lift hξ).test (f i)))) 0 := by
  apply test_of_part (ofResidue residue unit_lift hξ) (integers K).subtype
    (fun a => a.property) (w := amplitude x x.E) (mass_vanish x x.e_eq) hf
  intro n
  have h := (D.vanishes hξ n).mul_left b⁻¹
  rw [mul_zero] at h
  refine h.congr_fun fun i => ?_
  rw [he i n,hw,mul_left_comm (b⁻¹),inv_mul_cancel_left₀ hb]
  rfl

variable [CompleteSpace K]

private theorem both (h₃ : ‖(3:K)‖ < 1)
    (D : LeadingFamily x x.E P 1 Q)
    (hm : x.M = 1) (hb : residue x.B ≠ 0) (ht : 1+residue x.B ≠ 0) :
    (∀ j, HasSum (fun i => mass x x.E i * (integers K).subtype
      (coeff j ((g₁ K).test (D.j i 1)))) 0) ∧
    (∀ j, HasSum (fun i => mass x x.E i * (integers K).subtype
      (coeff j ((g₂ x.B ht).test (D.j i 2)))) 0) := by
  let _ := residue_char h₃
  have hs (n : ℕ) (hn : 0 < n) :
      HasSum (fun i => mass x x.E i * (integers K).subtype (coeff n (D.z i)))
        (((c:K)/2) * Pressure.z (2*n) * x.y^n) := by
    have hi := D.trace n hn
    rw [x.rows.equation _ (by omega)] at hi
    rw [x.y_eq,div_pow,← pow_mul]
    convert hi using 1
    ring
  have hint : ∀ a, ‖(integers K).subtype a‖ ≤ 1 := fun a => a.property
  let S := SectorSeries.ofTraces (integers K).subtype residue unit_lift hint
    (w := amplitude x x.E) x.y_small (mass_vanish x x.e_eq) D.sector D.divided hs
  have hm' : residue x.M = 1 := by rw [hm,map_one]
  have h₁ : residue x.M ≠ 0 := hm'.symm ▸ one_ne_zero
  have h₂ : residue x.M + residue x.B ≠ 0 := by rwa [hm']
  have hg₁ : ofResidue residue unit_lift h₁ = g₁ K := by simp only [g₁,hm']
  have hg₂ : ofResidue residue unit_lift h₂ = g₂ x.B ht := by simp only [g₂,hm']
  rw [← hg₁,← hg₂]
  constructor
  · exact isolated (x := x) S rfl h₁ (b := -1) (by norm_num)
      (f := fun i => D.j i 1)
      (fun i => ((D.sector i).ambient residue unit_lift h₁).1) (S.first_eq hb h₁)
  exact isolated (x := x) S rfl h₂ (b := -2) (by norm_num)
    (f := fun i => D.j i 2)
    (fun i => ((D.sector i).ambient residue unit_lift h₂).2.1) (S.second_eq hb h₂)


omit [CompleteSpace K] in
private theorem row_eq (D : LeadingFamily x x.E P 1 Q) (hm : x.M = 1)
    (i : Multi) (m : ℕ) (hn : m ≤ 3) :
    D.j i m = Mixed.liftRow (integers K).subtype 1 x.B P 1 Q m (i.1,i.2.2,i.2.1) := by
  apply PowerSeries.map_injective (integers K).subtype (integers K).subtype_injective
  rw [Mixed.liftRow_map,D.euler i m hn,D.actual,hm]
  rfl

omit [CompleteSpace K] [CharZero K] in
private theorem test_zero (G : Decay.PoleGroup (integers K)) : G.test 0 = 0 :=
  G.test_right G.split.right.zero_mem

omit [CompleteSpace K] in
theorem of_both (h₃ : ‖(3:K)‖ < 1) (E r l B : integers K) (hn : E ≠ 0)
    (ht : 1+residue B ≠ 0) (J : Multi → ℕ → PowerSeries (integers K))
    (hj : ∀ i, ∀ m ≤ 3, J i m =
      Mixed.liftRow (integers K).subtype 1 B P 1 Q m (i.1,i.2.2,i.2.1))
    (a : ∀ j, HasSum (fun i => (integers K).subtype (Implicit.weight E r l i) *
        (integers K).subtype (coeff j ((g₁ K).test (J i 1)))) 0)
    (b : ∀ j, HasSum (fun i => (integers K).subtype (Implicit.weight E r l i) *
        (integers K).subtype (coeff j ((g₂ B ht).test (J i 2)))) 0) :
    Implicit.Solution (readings K h₃) E r l (Q-1) (P-2) (B-1) := by
  have jzero (i : Multi) (m : ℕ) (hm : m ≤ 3) (ho : i.1 < m) : J i m = 0 := by
    rw [hj i m hm]
    exact Mixed.liftRow_zero _ (integers K).subtype_injective _ _ _ _ _ m hm _ ho
  have r₁ : HasSum (fun i => (integers K).subtype (Implicit.weight E r l i) * (integers K).subtype (l₁ (J i 1))) 0 := by
    have h := (a 1).neg
    simpa only [l₁,map_neg,mul_neg,neg_zero] using h
  have r₂ : HasSum (fun i => (integers K).subtype (Implicit.weight E r l i) * (integers K).subtype (l₂ h₃ (J i 1))) 0 := by
    have h := (a 1).sub ((a 2).mul_left ((integers K).subtype (half h₃)))
    rw [mul_zero,sub_zero] at h
    refine h.congr_fun fun i => ?_
    dsimp only [l₂]
    rw [map_sub,map_mul,mul_sub,mul_left_comm ((integers K).subtype (half h₃))]
  have r₃ : HasSum (fun i => (integers K).subtype (Implicit.weight E r l i) * (integers K).subtype (d B ht (J i 2))) 0 := by
    have h := (b 1).mul_left ((integers K).subtype (4*(1+B)))
    rw [mul_zero] at h
    refine h.congr_fun fun i => ?_
    dsimp only [d]
    rw [map_mul,mul_left_comm]
  have z₁ (i : Multi) (hi : i.1 < 1) : l₁ (J i 1) = 0 := by
    rw [jzero i 1 (by decide) hi,l₁,test_zero,map_zero,neg_zero]
  have z₂ (i : Multi) (hi : i.1 < 1) : l₂ h₃ (J i 1) = 0 := by
    rw [jzero i 1 (by decide) hi,l₂,test_zero,map_zero,map_zero,mul_zero,sub_zero]
  have z₃ (i : Multi) (hi : i.1 < 2) : d B ht (J i 2) = 0 := by
    rw [jzero i 2 (by decide) hi,d,test_zero,map_zero,mul_zero]
  have eB : 1+(B-1) = B := by ring
  have eP : 2+(P-2) = P := by ring
  have eQ : 1+(Q-1) = Q := by ring
  constructor
  · refine (shift (r := r) (l := l) hn 1 (f := fun i => l₁ (J i 1))
      z₁ r₁).congr_fun fun i => ?_
    dsimp only [readings]
    rw [eB,eP,eQ,hj _ _ (by decide)]
  · refine (shift (r := r) (l := l) hn 1 (f := fun i => l₂ h₃ (J i 1))
      z₂ r₂).congr_fun fun i => ?_
    dsimp only [readings]
    rw [eB,eP,eQ,hj _ _ (by decide)]
  · refine (shift (r := r) (l := l) hn 2 (f := fun i => d B ht (J i 2))
      z₃ r₃).congr_fun fun i => ?_
    dsimp only [readings]
    have hv : 1+residue (1+(B-1)) ≠ 0 := by rwa [eB]
    rw [dite_eq_left hv]
    simp only [eB,eP,eQ,hj _ 2 (by decide)]

theorem actual (h₃ : ‖(3:K)‖ < 1) (D : LeadingFamily x x.E P 1 Q)
    (hm : x.M = 1) (hb : residue x.B = 1) (hn : x.E ≠ 0) :
    Implicit.Solution (readings K h₃) x.E x.ρ (l x) (Q-1) (P-2) (x.B-1) := by
  have ht : 1+residue x.B ≠ 0 := by
    rw [hb,one_add_one_eq_two]
    have hu : IsUnit (2:integers K) := isUnit_iff_exists_inv.mpr ⟨half h₃, half_eq h₃⟩
    simpa only [map_ofNat] using (hu.map residue).ne_zero
  obtain ⟨a,b⟩ := both h₃ D hm (hb.symm ▸ one_ne_zero) ht
  exact of_both h₃ x.E x.ρ (l x) x.B hn ht D.j (row_eq D hm) a b

end Turns.ReversalMixed.Match
