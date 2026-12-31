import Turns.ReversalPolesWeights
import Turns.ReversalWalkCube

/-! # Local changes of scale and the last three residues

The normalization on the second stratum fixes the reversal half-trace
exactly, above the residue field. It preserves the full sequence of
trace equations and the strict smallness of the scale.
-/

noncomputable section
namespace Turns.Reversal.Poles
open Walk

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {s : K} {A B D : Mat K} {p : Pt (integers K)} {Q : ℚ}

def FirstCase (p : Pt (integers K)) : Prop :=
  residue (p 0) ≠ 0 ∧ ∀ i, i ≠ 0 → residue (p i) = 0

def SignedCase (p : Pt (integers K)) (a : ClosedResidue K) : Prop :=
  p 2 = 1 ∧ residue ∘ p = ![a,0,1,0,0,0,a,0]

abbrev SecondCase (p : Pt (integers K)) : Prop := SignedCase p 1
abbrev ThirdCase (p : Pt (integers K)) : Prop := SignedCase p (-1)

theorem norm_unit (r : integers K) (hr : residue r ≠ 0) : ‖(r : K)‖ = 1 :=
  le_antisymm r.property (not_lt.mp <| mt (valnorm_lt r).mpr hr)

theorem Represents.val (h : Represents p A B D) (j : Fin 8) :
    (p j : K) = compressed A B D j :=
  congrFun h j

theorem Represents.scale (h : Represents p A B D) (u : integers K) :
    Represents (fun j => u ^ weight j * p j) ((u : K) • A) ((u : K) • B) ((u : K) • D) := by
  funext j
  rw [compressed_scale,← h.val]
  rfl


theorem Normalized.pole_scale (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (u : integers K) (hn : ‖(u : K)‖ = 1) :
    Normalized Q ((u : K) * s) ((u : K) • A) ((u : K) • B) ((u : K) • D)
      (fun j => u ^ weight j * p j) ∧ ‖(u : K) * s‖ < 1 := by
  have hne : (u : K) ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)
  have hlt : ‖(u : K) * s‖ < 1 := by rwa [norm_mul,hn,one_mul]
  refine ⟨⟨mul_ne_zero hne h.nonzero, .inr ⟨hlt,?_⟩, h.repr.scale u, h.eq.rescale _⟩,hlt⟩
  obtain ⟨_,i,hi⟩ := h.scale.resolve_left (by intro e; simp [e] at hs)
  exact ⟨i, show ‖(u : K) ^ weight i * (p i : K)‖ = 1 by simp [norm_mul,norm_pow,hn,hi]⟩

theorem Normalized.first (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (h₁ : Stratum1 (residue ∘ p)) (hd : residue (p 3) = 0) : FirstCase p := by
  obtain ⟨h1,h2,h4,h5,h6,h7⟩ := h₁
  have h0 : ∀ i, i ≠ 0 → residue (p i) = 0 := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h1
    · exact h2
    · exact hd
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  refine ⟨?_,h0⟩
  obtain ⟨_,i,hi⟩ := h.scale.resolve_left (by intro e; simp [e] at hs)
  have hne : residue (p i) ≠ 0 := mt (valnorm_lt _).mp (by simp [hi])
  obtain rfl : i = 0 := by_contra fun hi' => hne (h0 i hi')
  exact hne


theorem signed_scale {u : integers K} (hu : u * p 2 = 1) (h₂ : Stratum2 (residue ∘ p))
    (hd : residue (p 3) = 0) :
    let p' : Pt (integers K) := fun j => u ^ weight j * p j
    SecondCase p' ∨ ThirdCase p' := by
  obtain ⟨_,hb,he,hg,hi,hh,ha⟩ := h₂
  simp only [Function.comp_apply] at hb he hg hi hh ha
  let a := residue u * residue (p 0)
  have hu' : residue u * residue (p 2) = 1 := by rw [← map_mul, hu,map_one]
  have ha' : a ^ 2 = 1 ^ 2 := by
    rw [hd] at ha
    rw [show a = _ from rfl, mul_pow,sub_eq_zero.mp ha.symm,← mul_pow,hu']
  have hv : SignedCase (fun j => u ^ weight j * p j) a := by
    refine ⟨by simpa [weight] using hu,?_⟩
    funext i
    fin_cases i <;> simp [weight,hb,he,hg,hi,hd,hh,hu,a]
    linear_combination residue u * residue (p 0) * hu'
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ha' with ha₁|ha₁
  · rw [ha₁] at hv; exact .inl hv
  · rw [ha₁] at hv; exact .inr hv


theorem Normalized.cases (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (hS : Stratum1 (residue ∘ p) ∨ Stratum2 (residue ∘ p)) (hd : residue (p 3) = 0) :
    ∃ (s' : K) (A' B' D' : Mat K) (p' : Pt (integers K)),
      Normalized Q s' A' B' D' p' ∧ ‖s'‖ < 1 ∧ (FirstCase p' ∨ SecondCase p' ∨ ThirdCase p') := by
  rcases hS with h₁|h₂
  · exact ⟨s,A,B,D,p,h,hs,.inl (h.first hs h₁ hd)⟩
  obtain ⟨u,hu⟩ := ((unit_iff_norm_one (p 2)).mpr (norm_unit _ h₂.1)).exists_left_inv
  have hn : ‖(u : K)‖ = 1 :=
    (unit_iff_norm_one _).mp <| isUnit_iff_exists_inv.mpr ⟨_,hu⟩
  obtain ⟨h',hs'⟩ := h.pole_scale hs u hn
  exact ⟨_,_,_,_,_,h',hs',.inr (signed_scale hu h₂ hd)⟩

theorem Normalized.first_bounds (h : Normalized Q s A B D p) (h₁ : FirstCase p) :
    ‖A.trace‖ = 1 ∧ ‖B.trace‖ < 1 ∧ ‖D.trace / 2‖ < 1 ∧
    ‖A.det‖ < 1 ∧ ‖B.det‖ < 1 ∧
    ‖(A*B).trace‖ < 1 ∧ ‖(A*D).trace‖ < 1 ∧ ‖(B*D).trace‖ < 1 := by
  have ha := norm_unit _ h₁.1
  rw [h.repr.val] at ha
  have hb : ∀ i : Fin 8, i ≠ 0 → ‖compressed A B D i‖ < 1 := fun i hi =>
    h.repr.val i ▸ (valnorm_lt _).mp (h₁.2 i hi)
  exact ⟨ha,hb 1 (by decide),hb 2 (by decide),hb 3 (by decide),hb 4 (by decide),
    hb 5 (by decide),hb 6 (by decide),hb 7 (by decide)⟩

end Turns.Reversal.Poles
