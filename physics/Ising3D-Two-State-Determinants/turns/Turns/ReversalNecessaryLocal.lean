import Turns.ReversalRepeatTables

/-!
# The original blocks at the repeated pole

The second residue forces a nonzero mixed trace, a simple spectrum for
the straight matrix and an invertible commutator. The all-orders
repetition lemma forces zero discriminant for the difference. We keep
the actual common rescalings throughout, so all these conclusions can
be transported back to the initial, unscaled solution.
-/
noncomputable section
namespace Turns.Reversal.Poles
open Walk

/-- Homogeneous restrictions on the original straight and reversal blocks. -/
structure Necessary {K : Type*} [Field K] (A D : Mat K) : Prop where
  trD : D.trace ≠ 0
  detD : D.det ≠ 0
  trA : A.trace ≠ 0
  trDiff : (A-D).trace ≠ 0
  disc : (A-D).trace^2 = 4*(A-D).det
  comm : (A*D-D*A).det ≠ 0
  simple : A.trace^2 ≠ 4*A.det
  mixed : (A*D).trace ≠ 0

section Alg
variable {K : Type*} [Field K] {A D : Mat K}

theorem Necessary.unscale {t : K} (h : Necessary (t • A) (t • D)) : Necessary A D := by
  have ht : t ≠ 0 := by intro he; exact h.trD (by simp [he])
  refine ⟨fun e => h.trD ?_, fun e => h.detD ?_, fun e => h.trA ?_, fun e => h.trDiff ?_,
    ?_, fun e => h.comm ?_, fun e => h.simple ?_, fun e => h.mixed ?_⟩
  · simp [e]
  · simp [e]
  · simp [e]
  · simp only [← smul_sub, Matrix.trace_smul, e, smul_zero]
  · have hh := h.disc
    rw [← smul_sub, Matrix.trace_smul, smul_eq_mul, mul_pow, Matrix.det_smul,
      Fintype.card_fin, mul_left_comm] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ ht) hh
  · rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,← smul_sub,← smul_sub,
      Matrix.det_smul,Matrix.det_smul,e,mul_zero,mul_zero]
  · rw [Matrix.trace_smul,smul_eq_mul,mul_pow,e,Matrix.det_smul,Fintype.card_fin]
    ring
  · rw [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul,e,smul_zero,smul_zero]

theorem comm_det (A D : Mat K) :
    (A*D-D*A).det = 4*A.det*D.det - D.det*A.trace^2 - A.det*D.trace^2 +
      A.trace*D.trace*(A*D).trace - (A*D).trace^2 := by
  simp only [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.sub_apply,Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

end Alg

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {Q : ℚ} {s : K} {A B D : Mat K} {p : Pt (integers K)}

theorem RepeatInput.equal_det [IsAlgClosed K] (h : RepeatInput Q s A B D)
    (h₃ : ‖(3:K)‖ < 1) : (A-D).det = 1 := by
  obtain ⟨W,hi,hw,hv,hm,_⟩ := h.tables h₃
  have hsmall : ∀ i, ‖repeatTuple A B D i‖ < 1 := by
    intro i
    fin_cases i
    · exact h.a
    · exact h.b
    · exact h.d
    · exact h.e
    · exact h.g
    · exact h.i
  obtain ⟨r,hr,hx,_⟩ := repeat_radius _ hsmall
  exact sub_eq_zero.mp (Repeated.exact_repetition h₃ hi hw.weights hv
    (norm_nonneg _) hr hx h.J h.small hm)

omit [CharZero K] in
private theorem nz_lift (t : integers K) {x : K} (hx : (integers K).subtype t = x)
    (hr : residue t ≠ 0) : x ≠ 0 := by
  rw [← hx]
  exact (map_ne_zero_iff _ (integers K).subtype_injective).mpr
    (fun e => hr (by rw [e,map_zero]))

private theorem at_midpoint [IsAlgClosed K] (h₃ : ‖(3 : K)‖ < 1)
    (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (hp : residue ∘ p = ![1,0,1,0,0,0,1,0]) (hdiff : A.trace-D.trace = 2) :
    Necessary A D := by
  have h0 : residue (p 0) = 1 := congrFun hp 0
  have h2 : residue (p 2) = 1 := congrFun hp 2
  have h3 : residue (p 3) = 0 := congrFun hp 3
  have h6 : residue (p 6) = 1 := congrFun hp 6
  have ha : (integers K).subtype (p 0) = A.trace := h.repr.val 0
  have hr : (integers K).subtype (p 2) = D.trace / 2 := h.repr.val 2
  have hd : (integers K).subtype (p 3) = A.det := h.repr.val 3
  have hh : (integers K).subtype (p 6) = (A*D).trace := h.repr.val 6
  have hrt : (integers K).subtype (2*p 2) = D.trace := by
    rw [map_mul, map_ofNat, hr]; ring
  have hf : (integers K).subtype (2*p 2^2) = D.det := by
    rw [map_mul, map_ofNat, map_pow, hr, det_reversal h.eq.reversal]
  have hv : ∀ i, residue (p i) = 0 → ‖compressed A B D i‖ < 1 := fun i hi => by
    rw [← h.repr.val]
    exact (valnorm_lt _).mp hi
  have hIn : RepeatInput Q s A B D := by
    refine ⟨h.eq,h.nonzero,hs,hdiff,?_,hv 1 (congrFun hp 1),hv 3 h3,hv 4 (congrFun hp 4),
      hv 5 (congrFun hp 5),hv 7 (congrFun hp 7),?_⟩
    · have hz := (valnorm_lt (p 0 - 1)).mp (by simp [h0])
      change ‖(integers K).subtype (p 0 - 1)‖ < 1 at hz
      rwa [map_sub,map_one,ha] at hz
    · let J : integers K := p 3 + 2*p 2^2 - p 0*(2*p 2) + p 6 - 1
      have he : (integers K).subtype J = (A-D).det - 1 := by
        have e : (A-D).det = A.det + D.det - A.trace*D.trace + (A*D).trace := by
          simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
          ring
        rw [show J = _ from rfl, map_sub,map_add,map_sub,map_add,map_mul _ (p 0),ha,hd,hh,hf,hrt,
          map_one,e]
      rw [← he]
      exact (valnorm_lt J).mp (by simp [J,h0,h2,h3,h6])
  have hn : D.trace/2 ≠ 0 := nz_lift _ hr (by rw [h2]; exact one_ne_zero)
  refine ⟨fun e => hn (by simp [e]), ?_, nz_lift _ ha (by simp [h0]), ?_, ?_, ?_, ?_,
    nz_lift _ hh (by simp [h6])⟩
  · rw [← det_reversal h.eq.reversal]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · rw [Matrix.trace_sub,hdiff]
    norm_num
  · rw [Matrix.trace_sub,hdiff,hIn.equal_det h₃]
    norm_num
  · let r := 2*p 2
    let f := 2*p 2^2
    let c : integers K := 4*p 3*f - f*p 0^2 - p 3*r^2 + p 0*r*p 6 - p 6^2
    apply nz_lift c
    · rw [comm_det]
      change (integers K).subtype r = _ at hrt
      change (integers K).subtype f = _ at hf
      simp only [c,map_add,map_mul,map_sub,map_pow,map_ofNat,hf,hd,ha,hh,hrt]
    · simp [c,r,f,h0,h2,h3,h6]
  · apply sub_ne_zero.mp
    apply nz_lift (p 0^2 - 4*p 3)
    · rw [map_sub,map_pow,map_mul,map_ofNat,ha,hd]
    · simp [h0,h3]

/-- An explicit unit normalizes the eigenvalue midpoint to one, while
leaving the residue coordinates unchanged. -/
theorem Normalized.second_necessary [IsAlgClosed K] (h : Normalized Q s A B D p)
    (hs : ‖s‖ < 1) (h₃ : ‖(3 : K)‖ < 1) (hp : SecondCase p) : Necessary A D := by
  let t := p 0 - 2*p 2
  have h0 : residue (p 0) = 1 := congrFun hp.2 0
  have h2 : residue (p 2) = 1 := congrFun hp.2 2
  have ht : residue t = -1 := by
    rw [show t = _ from rfl,map_sub,map_mul,map_ofNat,h0,h2]
    ring
  obtain ⟨v,hv⟩ := ((unit_iff_norm_one t).mpr (norm_unit _ (by rw [ht]; simp))).exists_left_inv
  let u := 2*v
  have hu : u*t = 2 := by rw [show u = _ from rfl,mul_assoc,hv,mul_one]
  have h3 : (3 : ClosedResidue K) = 0 := by
    let _ := residue_char h₃
    simpa using CharP.cast_eq_zero (ClosedResidue K) 3
  have hu' : residue u = 1 := by
    have hr := congrArg residue hu
    rw [map_mul,ht,map_ofNat] at hr
    linear_combination -hr - h3
  obtain ⟨h',hs'⟩ := h.pole_scale hs u (norm_unit _ (by rw [hu']; simp))
  apply Necessary.unscale (t := (u:K))
  apply at_midpoint h₃ h' hs'
  · funext j
    change residue (u ^ weight j * p j) = _
    rw [map_mul, map_pow, hu', one_pow, one_mul]
    exact congrFun hp.2 j
  · have hr := congrArg (integers K).subtype hu
    have ha : (integers K).subtype (p 0) = A.trace := h.repr.val 0
    have hd : (integers K).subtype (p 2) = D.trace / 2 := h.repr.val 2
    rw [map_mul, show t = _ from rfl,map_sub,map_mul _ 2 (p 2),map_ofNat,ha,hd] at hr
    rw [Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
    change (u:K)*(A.trace-2*(D.trace/2)) = 2 at hr
    linear_combination hr

end Turns.Reversal.Poles
