import Turns.ReversalPolesRepeat

/-! # Exact normalization at the two nonzero reversal residues -/
noncomputable section
namespace Turns.Reversal.Poles
open Walk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {Q : ℚ} {s : K} {A B D : Mat K} {p : Pt (integers K)}

omit [CharZero K] in
theorem Normalized.midpoint (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (h₃ : ‖(3 : K)‖ < 1) (z : integers K) (hz : z ^ 2 = 1)
    (hS : SignedCase p (residue z)) :
    ∃ (s' : K) (A' B' D' : Mat K) (p' : Pt (integers K)),
      Normalized Q s' A' B' D' p' ∧ ‖s'‖ < 1 ∧
      p' 0 = 2 + 2*z*p' 2 ∧
      residue ∘ p' = ![1,0,residue z,0,0,0,residue z,0] := by
  have h3 : (3 : ClosedResidue K) = 0 := by
    let _ := residue_char h₃
    simpa using CharP.cast_eq_zero (ClosedResidue K) 3
  have hz' : residue z ^ 2 = 1 := by rw [← map_pow,hz,map_one]
  have hz₀ : residue z ≠ 0 := by intro hh; simp [hh] at hz'
  obtain ⟨h2,hp⟩ := hS
  let y := p 0 - 2*z
  have hy : residue y = -residue z := by
    have ha : residue (p 0) = residue z := congrFun hp 0
    rw [show y = _ from rfl,map_sub,map_mul,map_ofNat,ha]
    ring

  obtain ⟨v,hv⟩ := ((unit_iff_norm_one y).mpr
    (norm_unit y (by rw [hy]; exact neg_ne_zero.mpr hz₀))).exists_left_inv
  let u := 2*v
  have hu : u*y = 2 := by rw [show u = _ from rfl,mul_assoc,hv,mul_one]
  have hu' : residue u = residue z := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr hz₀)
    rw [← hy,← map_mul,hu,map_ofNat,hy,mul_neg,← sq,hz']
    linear_combination h3
  obtain ⟨h',hs'⟩ := h.pole_scale hs u (norm_unit _ (hu'.symm ▸ hz₀))
  refine ⟨_,_,_,_,_,h',hs',?_,?_⟩
  · simp only [show weight 0 = 1 from rfl,show weight 2 = 1 from rfl,pow_one,h2,mul_one]
    dsimp [y] at hu
    linear_combination hu
  · funext i
    change residue (u ^ weight i * p i) = _
    rw [map_mul,map_pow,hu',show residue (p i) = _ from congrFun hp i]
    fin_cases i <;> simp [weight,hz',← sq]


theorem Normalized.repeatInput (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (hS : SecondCase p) (h₃ : ‖(3 : K)‖ < 1) :
    ∃ (s' : K) (A' B' D' : Mat K), RepeatInput Q s' A' B' D' := by
  obtain ⟨s',A',B',D',p',h',hs',ha,hp⟩ := h.midpoint hs h₃ 1 (by simp) (by simpa using hS)
  rw [map_one] at hp
  have hb : ∀ i, residue (p' i) = 0 → ‖compressed A' B' D' i‖ < 1 := fun i hi => by
    rw [← h'.repr.val]
    exact (valnorm_lt _).mp hi
  refine ⟨s',A',B',D',h'.eq,h'.nonzero,hs',?_,?_,hb 1 (congrFun hp 1),
    hb 3 (congrFun hp 3),hb 4 (congrFun hp 4),hb 5 (congrFun hp 5),hb 7 (congrFun hp 7),?_⟩
  · have hh := congrArg (integers K).subtype ha
    rw [map_add,map_mul,map_mul,map_one,map_ofNat] at hh
    change (p' 0 : K) = 2 + 2*1*(p' 2 : K) at hh
    rw [h'.repr.val,h'.repr.val] at hh
    change A'.trace = 2 + 2*1*(D'.trace / 2) at hh
    linear_combination hh


  · have h0 : residue (p' 0) = 1 := congrFun hp 0
    have he : residue (p' 0 - 1) = 0 := by simp [h0]
    have hn := (valnorm_lt _).mp he
    rw [← ValuationSubring.subtype_apply,map_sub,map_one,ValuationSubring.subtype_apply,
      h'.repr.val] at hn
    exact hn
  · have h0 : residue (p' 0) = 1 := congrFun hp 0
    have h2 : residue (p' 2) = 1 := congrFun hp 2
    have h3 : residue (p' 3) = 0 := congrFun hp 3
    have h6 : residue (p' 6) = 1 := congrFun hp 6
    let J : integers K := p' 3 + 2*p' 2 ^ 2 - p' 0*(2*p' 2) + p' 6 - 1
    have hJ : residue J = 0 := by simp [J,h0,h2,h3,h6]
    have he : (integers K).subtype J = (A'-D').det - 1 := by
      have hdet : (A'-D').det = A'.det+D'.det-A'.trace*D'.trace+(A'*D').trace := by
        simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
        ring
      simp only [J,map_sub,map_add,map_mul,map_ofNat,map_one,map_pow,
        ValuationSubring.subtype_apply,h'.repr.val]
      rw [hdet,← det_reversal h'.eq.reversal]
      simp [compressed,show 2 * (D'.trace / 2) = D'.trace by ring]
    rw [← he]
    exact (valnorm_lt _).mp hJ

end Turns.Reversal.Poles
