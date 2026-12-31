import Turns.ReversalMomentScale
import Turns.ReversalPolesMidpoint
import Turns.ReversalMomentResidueTensor

/-! # Small coordinates after normalizing the final pole -/

noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles Walk
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def Small (r j q p e g b : K) : Prop :=
  ‖1-2*r‖ < 1 ∧ ‖j‖ < 1 ∧ ‖q‖ < 1 ∧ ‖p‖ < 1 ∧
  ‖e‖ < 1 ∧ ‖g‖ < 1 ∧ ‖b‖ < 1


theorem chart [CharZero K] {Q : ℚ} {s : K} {A B D : Mat K} {Y : Pt (integers K)}
    (h : Normalized Q s A B D Y) (hs : ‖s‖ < 1) (hS : ThirdCase Y) (h3 : ‖(3:K)‖ < 1) :
    ∃ (s' : K) (A' B' D' : Mat K) (r j q p e g b : K),
      s' ≠ 0 ∧ ‖s'‖ < 1 ∧ Rows Q s' A' B' D' ∧
      compressed A' B' D' = LastPole.Tensor.point r j q p e g b ∧ Small r j q p e g b := by
  obtain ⟨t,A',B',D',X,h',ht,ha,hX⟩ := h.midpoint hs h3 (-1) (by simp) (by simpa using hS)
  rw [map_neg,map_one] at hX
  have h₃ : (3 : ClosedResidue K) = 0 := by
    let _ := residue_char h3
    simpa using CharP.cast_eq_zero (ClosedResidue K) 3
  have h₂ : residue (2 : integers K) ≠ 0 := by
    rw [map_ofNat,show (2 : ClosedResidue K) = -1 by linear_combination h₃]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨v,hv⟩ := ((unit_iff_norm_one _).mpr (norm_unit _ h₂)).exists_right_inv
  let r := X 2
  let j := v*(X 3-(1-2*r)+X 6-2*r*(1-r))
  let q := X 5-X 1
  let p := X 3-(1-2*r)-j
  let g := X 7+q-2*X 4


  have hj : 2*j = X 3-(1-2*r)+X 6-2*r*(1-r) := by rw [show j = _ from rfl,← mul_assoc,hv,one_mul]
  let ι := (integers K).subtype
  refine ⟨t,A',B',D',ι r,ι j,ι q,ι p,ι (X 4),ι g,ι (X 1),h'.nonzero,ht,h'.eq,?_,?_⟩
  · have hP : X = LastPole.Tensor.point r j q p (X 4) g (X 1) := by
      funext i
      fin_cases i <;> simp [LastPole.Tensor.point, p, q, g, r, ha] <;> try ring1
      dsimp only [r] at hj
      linear_combination -hj
    calc
      _ = ι ∘ X := h'.repr.symm
      _ = ι ∘ LastPole.Tensor.point r j q p (X 4) g (X 1) := congrArg (ι ∘ ·) hP
      _ = _ := by funext i; fin_cases i <;> simp [LastPole.Tensor.point,map_ofNat]
  · have h1 : residue (X 1) = 0 := congrFun hX 1
    have h2 : residue r = -1 := congrFun hX 2
    have hd : residue (X 3) = 0 := congrFun hX 3
    have he : residue (X 4) = 0 := congrFun hX 4
    have h5 : residue (X 5) = 0 := congrFun hX 5
    have h6 : residue (X 6) = -1 := congrFun hX 6
    have h7 : residue (X 7) = 0 := congrFun hX 7


    have hx : residue (1-2*r) = 0 := by
      rw [map_sub,map_mul,map_ofNat,map_one,h2]
      linear_combination h₃
    have hj₀ : residue j = 0 := by
      rw [show j = _ from rfl,map_mul,map_sub,map_add,map_sub,hx,hd,h6,map_mul,
        map_mul,map_ofNat,map_sub,map_one,h2]
      linear_combination residue v * h₃
    have hq : residue q = 0 := by simp [q,h5,h1]
    have hp : residue p = 0 := by rw [show p = _ from rfl,map_sub,map_sub,hx,hd,hj₀]; simp
    have hg : residue g = 0 := by simp [g,h7,hq,he]
    rw [Small,← map_ofNat ι 2,← map_mul,← map_one ι,← map_sub]
    exact ⟨(valnorm_lt _).mp hx,(valnorm_lt _).mp hj₀,(valnorm_lt _).mp hq,
      (valnorm_lt _).mp hp,(valnorm_lt _).mp he,(valnorm_lt _).mp hg,(valnorm_lt _).mp h1⟩

end Turns.ReversalMoment
