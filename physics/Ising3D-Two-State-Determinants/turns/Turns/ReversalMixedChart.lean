import Turns.ReversalMixedEnd
import Turns.ReversalMixedRawRegular
import Turns.ReversalMixedLift
import Turns.ReversalRepeatScaled

/-!
# Conversion from the second scale to the mixed chart

The normalized invariant formulas follow from the determinant and
the degree-two reversal equation. No simultaneous triangularization
or choice of coordinates on the three matrices is required.
-/
noncomputable section
namespace Turns.ReversalMixed
open Walk Reversal.Poles

section Algebra
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem det_sub (A C : Mat K) :
    (A-C).det = A.det+C.det-A.trace*C.trace+(A*C).trace := by
  simp [Matrix.trace,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

set_option maxHeartbeats 450000 in
theorem mixed_chart {U V W : Mat K} {r B D E G I M μ : K}
    (hu : μ*M = 1) (hdiff : U.trace-W.trace = 2) (hdet : (U-W).det = 1)
    (hrev : (W^2).trace = 0) (ha : U.trace-1 = r*M) (hb : V.trace = r*B)
    (hd : U.det = r*D) (he : V.det = r^2*E) (hg : (U*V).trace = r*G)
    (hi : (V*W).trace = r*I) :
    Walks.inputs ((2:K) • U) ((2:K) • V) ((2:K) • W) =
    branchCoords (μ^2*E) (μ*B) (μ*(D-M)) (μ*(G-r*M*B)) (r*M) (μ*(2*I-2*r*M*B)) := by
  have ha' : U.trace = 1+r*M := by linear_combination ha
  have hc : W.trace = r*M-1 := by linear_combination ha-hdiff
  have hf : W.det = (r*M-1)^2/2 := by
    rw [← det_reversal hrev,hc]
    ring
  have hh : (U*W).trace = ((r*M)^2-1)/2+r*M-r*D := by
    rw [det_sub,ha',hd,hf,hc] at hdet
    linear_combination hdet
  unfold Walks.inputs branchCoords
  simp only [Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul,
    smul_mul_assoc, mul_smul_comm, ha',hb,hc,hd,he,hf,hg,hh,hi]
  congr 1
  all_goals first
    | ring1
    | linear_combination -2*r*B*hu
    | linear_combination -4*r*(D-M)*hu
    | linear_combination -4*r^2*E*(μ*M+1)*hu
    | linear_combination -4*r*G*hu
    | linear_combination 4*r*(D-M)*hu
    | linear_combination -4*r*I*hu
end Algebra

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} (x : RepeatScaled c K)

abbrev p := x.D-x.M
abbrev q := x.G-x.ρ*x.M*x.B
abbrev l := 2*x.I-2*x.ρ*x.M*x.B

theorem normalized_coords (μ : integers K) (hμ : μ*x.M = 1) :
    let ι := (integers K).subtype
    Walks.inputs ((2:K) • x.U) ((2:K) • x.V) ((2:K) • x.W) =
    branchCoords (ι (μ^2*x.E)) (ι (μ*x.B)) (ι (μ*p x)) (ι (μ*q x))
      (ι (x.ρ*x.M)) (ι (μ*l x)) := by
  dsimp only
  simp only [map_mul,map_sub,map_pow,map_ofNat,p,q,l]
  exact mixed_chart (congrArg (integers K).subtype hμ) x.diff x.det x.rows.reversal
    x.a x.b x.d x.e x.g x.i

def PrincipalInput : Prop :=
  ∀ μ u P Q : integers K, μ*x.M = 1 → residue x.M = residue x.B →
    (μ^2*x.E)*P = μ*p x → (μ^2*x.E)*Q = μ*q x →
    residue P = 2 → residue Q = 1 → x.E ≠ 0 →
    residue u = 1 → 2*(μ^2*x.E) = u*(u-1) →
    Implicit.RawInput (residue (K := K)) (Ideal.span {(3:integers K)})
      u (x.ρ*x.M) P Q (μ*x.B)

variable [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
lemma unit_lift (t : integers K) (ht : residue t ≠ 0) : IsUnit t :=
  (unit_iff_norm_one _).mpr (norm_unit _ ht)

theorem chart_exclusion (h₃ : ‖(3:K)‖ < 1) (h : PrincipalInput x)
    (hmb : residue x.M = residue x.B) (hb : residue x.B ≠ 0)
    {μ P Q : integers K} (hμ : μ*x.M = 1)
    (hp : (μ^2*x.E)*P = μ*p x) (hq : (μ^2*x.E)*Q = μ*q x)
    (hP : residue P = 2) (hQ : residue Q = 1) (hne : x.E ≠ 0) : False := by
  let := integers_hausdorff h₃
  let := residue_char h₃
  obtain ⟨u,hu,he⟩ := exists_k (μ^2*x.E) (by rw [map_mul,x.e_eq,mul_zero])
  have hf := h μ u P Q hμ hmb hp hq hP hQ hne hu he
  have hc := normalized_coords x μ hμ
  rw [← hp,← hq] at hc
  have hn : x.ρ*x.M ≠ 0 :=
    mul_ne_zero (fun h₀ => x.rho_ne (by rw [h₀]; rfl))
      (fun h₀ => hb (by rw [← hmb,h₀,map_zero]))
  have hB : residue (μ*x.B) = 1 := by rw [map_mul,← hmb,← map_mul,hμ,map_one]
  have hr : residue (x.ρ*x.M) = 0 := by rw [map_mul,x.rho_small,zero_mul]
  obtain ⟨j,hj⟩ := (hf.input hr).force unit_lift fg_three radical_three hu he hr hn hP hQ hB
  refine no_branch_rows residue (integers K).subtype (integers K).subtype_injective
    j (u-1) (x.ρ*x.M) (μ*l x) hn (by rw [map_sub,hu,map_one,sub_self]) hr
    (by simp [l,x.i_eq,x.rho_small]) ?_ (x.rows.rescale 2)
  rw [hc,map_sub,map_one]
  exact branch_params (branch_map (integers K).subtype hj)
    (by simpa only [map_mul,map_ofNat,map_sub,map_one] using congrArg (integers K).subtype he)

end Turns.ReversalMixed
