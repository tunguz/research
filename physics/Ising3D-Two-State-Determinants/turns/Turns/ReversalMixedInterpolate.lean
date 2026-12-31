import Turns.ReversalMixedSampleSum

/-!
# Simultaneous polynomial representatives

Represent any finite sample of small arguments at the requested
precision. The leading coefficients have additional prescribed jets.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial
variable {R k : Type*} [CommRing R] [Field k]

structure Interpolation (φ : R →+* k) (I : Ideal R) (m : Readings R) : Prop where
  first : ∀ i, Approximable φ I (m.first i)
  second : ∀ i, Approximable φ I (m.second i)
  moving : ∀ i, Approximable φ I (m.moving i)
  simple : ∀ x y z, φ z=0 → m.first (0,0,0) x y z=y ∧ m.second (0,0,0) x y z=0
  fixed : ∀ s : Set (Triple R), s.Finite →
    (∀ x y z, (x,y,z) ∈ s → φ x=0 ∧ φ y=0 ∧ φ z=0) →
    ∃ d, Approx I s (m.moving (0,0,0)) d ∧
      dden (1:k[X][X])*pin φ d = dnum (1:k[X][X]) (2+X) (1+C X) ∧
      X^3 ∣ dden (1+X:k[X])*value (red φ d) seed 0 - dnum (1+X:k[X]) 2 (1+seed)
  phase : ∀ s : Set (Triple R), s.Finite →
    (∀ x y z, (x,y,z) ∈ s → φ x=0 ∧ φ y=0 ∧ φ z=0) →
    ∃ v, Approx I s (m.second (0,1,0)) v ∧ PhaseInput (value (red φ v) seed 0)

structure Samples (φ : R →+* k) (I : Ideal R) (m : Readings R) (s : Set (Triple R)) where
  F : Chart R
  G : Chart R
  H : Chart R
  first : ∀ i, Approx I s (m.first i) (F i)
  second : ∀ i, Approx I s (m.second i) (G i)
  moving : ∀ i, Approx I s (m.moving i) (H i)
  initial : RawLeading φ ⟨F (0,0,0), G (0,0,0), F (0,1,0), G (0,1,0), H (0,0,0), 0⟩

variable {φ : R →+* k} {I : Ideal R} {m : Readings R} {s : Set (Triple R)}

theorem Interpolation.samples (h : Interpolation φ I m) (hs : s.Finite)
    (hz : ∀ x y z, (x,y,z) ∈ s → φ x=0 ∧ φ y=0 ∧ φ z=0) :
    Nonempty (Samples φ I m s) := by
  choose f hf using fun i => h.first i s hs hz
  choose g hg using fun i => h.second i s hs hz
  choose t ht using fun i => h.moving i s hs hz
  obtain ⟨d,hd,he,hj⟩ := h.fixed s hs hz
  obtain ⟨v,hv,hp⟩ := h.phase s hs hz
  let F : Chart R := fun i => if i=(0,0,0) then X else f i
  let G : Chart R := fun i => if i=(0,0,0) then 0 else if i=(0,1,0) then v else g i
  let H : Chart R := fun i => if i=(0,0,0) then d else t i
  refine ⟨F,G,H,?_,?_,?_,?_⟩
  · intro i
    unfold F
    split
    next e =>
      subst i
      intro x y z hxyz
      rw [subst_X,(h.simple x y z (hz x y z hxyz).2.2).1,sub_self]
      exact I.zero_mem
    next => exact hf i
  · intro i
    unfold G
    split
    next e =>
      subst i
      intro x y z hxyz
      rw [map_zero,(h.simple _ _ _ (hz x y z hxyz).2.2).2,sub_self]
      exact I.zero_mem
    next =>
      split
      next e => subst i; exact hv
      next => exact hg i
  · intro i
    unfold H
    split
    next e => subst i; exact hd
    next => exact ht i
  · refine ⟨?_,?_,he,hj,?_⟩
    · simp [F,red]
    · simp [G,red]
    · simpa only [G, Prod.mk.injEq, and_self, zero_ne_one, one_ne_zero, and_false,
        false_and, ↓reduceIte] using hp

def Samples.raw (o : Samples φ I m s) (E r l : R) (S : Finset (Triple ℕ))
    (a : R[X][X]) : Raw R :=
  ⟨total o.F E 0 l S, total o.G E 0 l S, higher o.F E r l S, higher o.G E r l S,
    total o.H E r l S, a⟩

lemma Samples.raw_leading (o : Samples φ I m s) {E r l : R} {S : Finset (Triple ℕ)}
    (a : R[X][X]) (hE : φ E=0) (hr : φ r=0) (hl : φ l=0)
    (h0 : (0,0,0)∈S) (h1 : (0,1,0)∈S) : RawLeading φ (o.raw E r l S a) := by
  have hd : pin φ (total o.H E r l S) = pin φ (o.H (0,0,0)) := by
    simp only [pin,RingHom.comp_apply,red_total φ o.H hE hr hl S h0]
  constructor
  · dsimp only [raw]
    rw [red_total φ o.F hE (map_zero φ) hl S h0]
    exact o.initial.l₁
  · dsimp only [raw]
    rw [red_total φ o.G hE (map_zero φ) hl S h0]
    exact o.initial.l₂
  · dsimp only [raw]
    rw [hd]
    exact o.initial.moving
  · dsimp only [raw]
    rw [red_total φ o.H hE hr hl S h0]
    exact o.initial.moving₂
  · dsimp only [raw]
    rw [red_higher φ o.G hE hr hl S h1]
    exact o.initial.phase

end Turns.ReversalMixed.Implicit
