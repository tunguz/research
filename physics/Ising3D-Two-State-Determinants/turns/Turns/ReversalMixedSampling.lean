import Turns.ReversalMixedSimultaneous
import Turns.ReversalMixedChart

/-!
# Jointly sampling the actual solution and both formal branches

This produces the hypotheses of the finite implicit comparison at
each precision, including the scaling factor on its final equation.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles

theorem Candidate.unique {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u r p p' q q' b b' : R} {j : Bool} (h : Candidate j u r p q b)
    (h' : Candidate j u r p' q' b') (hu : u ≠ 0) : p=p' ∧ q=q' ∧ b=b' :=
  ⟨mul_left_cancel₀ hu (h.p.trans h'.p.symm),mul_left_cancel₀ hu (h.q.trans h'.q.symm),
    mul_left_cancel₀ (by norm_num : (2:R) ≠ 0) (h.b.trans h'.b.symm)⟩

namespace Implicit
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem sample (h₃ : ‖(3:K)‖ < 1) {m : Readings (integers K)} {E r l u P Q B : integers K}
    (hi : ∀ n, Interpolation residue (precision K n) m)
    (hE : residue E=0) (hr : residue r=0) (hl : residue l=0)
    (hu : residue u=1) (hp : residue P=2) (hq : residue Q=1) (hb : residue B=1)
    (hsol : Solution m E r l (Q-1) (P-2) (B-1))
    (haxis : ∀ x z, residue x=0 → residue z=0 →
      ∃ y, residue y=0 ∧ AxisSolution m E l x y z)
    (hc : ∀ j p q b, Candidate j u r p q b → Solution m E r l (q-1) (p-2) (b-1)) :
    RawInput residue (Ideal.span {(3:integers K)}) u r P Q B := by
  let := residue_char h₃
  have hn : u ≠ 0 := (unit_lift u (by rw [hu]; exact one_ne_zero)).ne_zero
  choose p q b cand using fun j => candidate_exists residue unit_lift j hu r
  let c : Bool → Triple (integers K) := fun j => (q j-1,p j-2,b j-1)
  let s := insert (Q-1,P-2,B-1) (Set.range c)
  have hs : s.Finite := (Set.finite_range _).insert _
  have hz : ∀ x y z, (x,y,z) ∈ s → residue x=0 ∧ residue y=0 ∧ residue z=0 := by
    intro x y z ht
    rcases ht with ht|⟨j,hj⟩
    · simp only [Prod.mk.injEq] at ht
      obtain ⟨rfl,rfl,rfl⟩ := ht
      simp [hp,hq,hb,map_ofNat]
    · unfold c at hj
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl,rfl,rfl⟩ := hj
      exact centered (cand j) hu hr
  have hsols : ∀ x y z, (x,y,z) ∈ s → Solution m E r l x y z := by
    intro x y z ht
    rcases ht with ht|⟨j,hj⟩
    · simp only [Prod.mk.injEq] at ht
      obtain ⟨rfl,rfl,rfl⟩ := ht
      exact hsol
    · unfold c at hj
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl,rfl,rfl⟩ := hj
      exact hc j _ _ _ (cand j)
  intro n
  obtain ⟨w,hw,h⟩ := finite_system m E r l n (hi n) s hs hz hsols haxis hE hr hl
  refine ⟨w,hw,h _ _ _ (.inl rfl),?_⟩
  intro j p' q' b' hc'
  obtain ⟨rfl,rfl,rfl⟩ := hc'.unique (cand j) hn
  exact h _ _ _ (.inr ⟨j,rfl⟩)

end Implicit
end Turns.ReversalMixed
