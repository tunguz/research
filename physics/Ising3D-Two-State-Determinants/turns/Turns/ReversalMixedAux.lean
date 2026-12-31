import Turns.ReversalMixedSamples

/-!
# Eliminating the auxiliary axis at finite precision

For one finite set of samples, a single polynomial in Q−1 and B−1
can replace all the auxiliary P-coordinates. The construction iterates
the first equation until every sample has stabilized modulo the ideal.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial Filter

variable {R k : Type*} [CommRing R] [Field k]

theorem subst_axis (l : Tri R) (a : R[X][X]) (x y z : R) :
    subst x y z (C (l.eval a)) = subst x (value a z x) z l := by
  simp only [subst, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom,
    map_C,eval_C,value_swap,Polynomial.map_map]
  exact (eval_map_apply ((evalRingHom x).comp (mapRingHom (evalRingHom z))) a).symm

def axisIter (l : Tri R) : ℕ → R[X][X]
  | 0 => 0
  | n+1 => (X-l).eval (axisIter l n)

theorem axisConverge (φ : R →+* k) (I : Ideal R) (hfg : I.FG)
    (ht : ∀ x, φ x = 0 → x ∈ I.radical) (l : Tri R) (hred : red φ l = X)
    {x y z : R} (hx : φ x = 0) (hy : φ y = 0) (hz : φ z = 0) (he : subst x y z l ∈ I) :
    ∀ᶠ n in atTop, value (axisIter l n) z x - y ∈ I := by
  have hp : pin φ (X-l) = 0 := by
    simp [pin,hred,show red φ X = X by simp [red]]
  have hd : φ ((dx (X-l)).coeff 0) = 0 ∧ φ ((dy (X-l)).coeff 0) = 0 := by
    rw [← pin_dx,← pin_dy,hp]
    simp [dx,dy]
  obtain ⟨N,hN⟩ := converge φ I hfg ht (C (C x)) (atZ (X-l) z) hx hy
    (by simp [dx,dy]) (zero_derivatives _ hz hd) (by simp [value])
    (by rw [← subst_apply,map_sub,subst_X,sub_right_comm,sub_self,zero_sub]; exact I.neg_mem he)
    (fun _ => x) (fun n => value (axisIter l n) z x) hx (by simp [axisIter,value])
    (by simp [value]) (fun n => by
      rw [axisIter,← subst_apply,← subst_axis _ _ x y]
      simp [subst,value_swap])
  exact eventually_atTop.2 ⟨N,fun n hn => (hN n hn).2⟩

theorem auxiliary (φ : R →+* k) (I : Ideal R) (hfg : I.FG)
    (ht : ∀ x, φ x = 0 → x ∈ I.radical) (l₁ l₂ : Tri R)
    (hred : red φ l₁ = X) (s : Set (R × R × R)) (hs : s.Finite)
    (h₀ : ∀ x y z, (x,y,z) ∈ s → φ x = 0 ∧ φ y = 0 ∧ φ z = 0)
    (he : ∀ x y z, (x,y,z) ∈ s → subst x y z l₁ ∈ I ∧ subst x y z l₂ ∈ I) :
    ∃ a : R[X][X], ∀ x y z, (x,y,z) ∈ s →
      subst x y z (C (l₁.eval a)) ∈ I ∧ subst x y z (C (l₂.eval a)) ∈ I := by
  have h : ∀ᶠ n in atTop, ∀ u ∈ s, value (axisIter l₁ n) u.2.2 u.1 - u.2.1 ∈ I := by
    apply (eventually_all_finite hs).2
    rintro ⟨x,y,z⟩ hu
    obtain ⟨hx,hy,hz⟩ := h₀ x y z hu
    exact axisConverge φ I hfg ht l₁ hred hx hy hz (he x y z hu).1
  obtain ⟨n,hn⟩ := h.exists
  refine ⟨axisIter l₁ n,fun x y z hxyz => ?_⟩
  have transfer (f : Tri R) (hf : subst x y z f ∈ I) :
      subst x y z (C (f.eval (axisIter l₁ n))) ∈ I := by
    rw [subst_axis,subst_apply]
    rw [subst_apply] at hf
    exact (I.sub_mem_iff_left hf).mp
      (value_congr I (atZ f z) (by simp) (hn (x,y,z) hxyz))
  exact ⟨transfer l₁ (he x y z hxyz).1,transfer l₂ (he x y z hxyz).2⟩

end Turns.ReversalMixed.Implicit
