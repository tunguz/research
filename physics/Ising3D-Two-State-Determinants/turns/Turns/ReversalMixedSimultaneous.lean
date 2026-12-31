import Turns.ReversalMixedInterpolate
import Turns.ReversalMixedAux

/-!
# Converting the complete sums into a single implicit system

The actual point and both comparison points must share the same finite
system at each precision. Insert all of them, together with their auxiliary
axis points, into one finite set. A common finite partial sum suffices by
convergence of each of the finitely many series.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Filter Polynomial Reversal.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem finite_system (m : Readings (integers K)) (E r l : integers K) (n : ℕ)
    (ho : Interpolation residue (precision K n) m)
    (s : Set (Triple (integers K))) (hs : s.Finite)
    (hz : ∀ x y z, (x,y,z) ∈ s → residue x=0 ∧ residue y=0 ∧ residue z=0)
    (hsol : ∀ x y z, (x,y,z) ∈ s → Solution m E r l x y z)
    (haxis : ∀ x z, residue x=0 → residue z=0 →
      ∃ y, residue y=0 ∧ AxisSolution m E l x y z)
    (hE : residue E=0) (hr : residue r=0) (hl : residue l=0) :
    ∃ w : Raw (integers K), RawLeading residue w ∧
      ∀ x y z, (x,y,z) ∈ s → Zeros w (precision K n) r x y z := by
  have ex (t : Triple (integers K)) :
      ∃ y, t ∈ s → residue y=0 ∧ AxisSolution m E l t.1 y t.2.2 := by
    obtain ⟨x,y,z⟩ := t
    by_cases ht : (x,y,z) ∈ s
    · obtain ⟨y',hy'⟩ := haxis x z (hz x y z ht).1 (hz x y z ht).2.2
      exact ⟨y',fun _ => hy'⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  choose Y hY using ex
  let s₀ := (fun t => (t.1,Y t,t.2.2)) '' s
  have hs₀ : s₀.Finite := hs.image _
  have hz₀ : ∀ x y z, (x,y,z) ∈ s₀ → residue x=0 ∧ residue y=0 ∧ residue z=0 := by
    rintro x y z ⟨⟨x',y',z'⟩,ht,he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨(hz _ _ _ ht).1,(hY _ ht).1,(hz _ _ _ ht).2.2⟩
  obtain ⟨o⟩ := ho.samples (hs.union hs₀)
    (fun x y z ht => ht.elim (hz x y z) (hz₀ x y z))
  have e1 : ∀ᶠ S : Finset (Triple ℕ) in atTop, ∀ t∈s,
      subst t.1 t.2.1 t.2.2 (total o.F E r l S) ∈ precision K n ∧
      subst t.1 t.2.1 t.2.2 (total o.G E r l S) ∈ precision K n ∧
      subst t.1 t.2.1 t.2.2 (total o.H E r l S) ∈ precision K n := by
    apply (eventually_all_finite hs).mpr
    rintro ⟨x,y,z⟩ ht
    have h := hsol x y z ht
    exact (h.first.eventually o.first (.inl ht)).and
      ((h.second.eventually o.second (.inl ht)).and (h.moving.eventually o.moving (.inl ht)))
  have e0 : ∀ᶠ S : Finset (Triple ℕ) in atTop, ∀ t∈s₀,
      subst t.1 t.2.1 t.2.2 (total o.F E 0 l S) ∈ precision K n ∧
      subst t.1 t.2.1 t.2.2 (total o.G E 0 l S) ∈ precision K n := by
    apply (eventually_all_finite hs₀).mpr
    rintro _ ⟨t,ht,rfl⟩
    have h := (hY t ht).2
    have hm : (t.1,Y t,t.2.2) ∈ s ∪ s₀ := .inr ⟨t,ht,rfl⟩
    exact (h.first.eventually o.first hm).and (h.second.eventually o.second hm)
  obtain ⟨S,hS,hmain,h0⟩ :=
    ((eventually_ge_atTop ({(0,0,0),(0,1,0)} : Finset (Triple ℕ))).and (e1.and e0)).exists
  have hS₀ : (0,0,0) ∈ S := hS (by simp)
  have hS₁ : (0,1,0) ∈ S := hS (by simp)
  have hF : red residue (total o.F E 0 l S) = X := by
    rw [red_total residue o.F hE (map_zero _) hl S hS₀]
    exact o.initial.l₁
  obtain ⟨a,ha⟩ := auxiliary residue (precision K n) (fg_three n) (radical_three n)
    (total o.F E 0 l S) (total o.G E 0 l S) hF s₀ hs₀ hz₀ (fun x y z h => h0 (x,y,z) h)
  refine ⟨o.raw E r l S a,o.raw_leading a hE hr hl hS₀ hS₁,?_⟩
  intro x y z h
  obtain ⟨hf,hg,hh⟩ := hmain (x,y,z) h
  obtain ⟨hap,haq⟩ := ha x (Y (x,y,z)) z ⟨(x,y,z),h,rfl⟩
  constructor
  · dsimp only [Raw.first, Samples.raw]
    rw [total_split]
    exact hf
  · dsimp only [Raw.second, Samples.raw]
    rw [total_split]
    exact hg
  · exact hh
  · rw [subst_axis] at hap ⊢
    exact hap
  · rw [subst_axis] at haq ⊢
    exact haq

end Turns.ReversalMixed.Implicit
