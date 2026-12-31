import Turns.ReversalMixedJacobian
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Implicit substitution at finite precision

Work with a pair of polynomial updates whose linearization in the
two dependent variables is zero at the closed point. At any finite
precision and at any approximate solution, simultaneous iteration
converges modulo that precision. The required iteration count can
depend on all parameters and on the precision.
-/
noncomputable section
namespace Turns.ReversalMixed
open Polynomial

variable {R S k : Type*} [CommRing R] [CommRing S] [Field k]

theorem value_map (ι : R →+* S) (f : R[X][X]) (a b : R) :
    ι (value f a b) = value (f.map (mapRingHom ι)) (ι a) (ι b) := by
  rw [value,value,← eval_map_apply]
  have h := eval_map_apply (mapRingHom ι) (p := f) (C b)
  rw [coe_mapRingHom,map_C] at h
  rw [h]

theorem value_congr (I : Ideal R) (f : R[X][X]) {x y a b : R}
    (hx : x-a ∈ I) (hy : y-b ∈ I) : value f x y - value f a b ∈ I := by
  rw [← Ideal.Quotient.eq,value_map,value_map,
    Ideal.Quotient.eq.mpr hx,Ideal.Quotient.eq.mpr hy]

namespace Implicit

def dx (f : R[X][X]) := (f.coeff 0).coeff 1
def dy (f : R[X][X]) := (f.coeff 1).coeff 0

lemma elevated (I J : Ideal R) (n : ℕ) {x y : R} (hx : x ∈ J^n ⊔ I) (hy : y ∈ J) :
    x*y ∈ J^(n+1) ⊔ I := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [pow_succ,add_mul]
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mul_mem_mul ha hy,_,I.mul_mem_right _ hb,rfl⟩

lemma improves (I J : Ideal R) (hi : I ≤ J) (n : ℕ) (f : R[X][X])
    {a b x y d : R} (ha : a ∈ J) (hb : b ∈ J) (h₁ : dx f ∈ J) (h₂ : dy f ∈ J)
    (hx : x-a ∈ J^(n+1) ⊔ I) (hy : y-b ∈ J^(n+1) ⊔ I)
    (h : value f a b-d ∈ I) : value f x y-d ∈ J^(n+1+1) ⊔ I := by
  have hle : J^(n+1) ⊔ I ≤ J := sup_le (by simpa using
    (Ideal.pow_le_pow_right (show 1 ≤ n+1 by omega) : J^(n+1) ≤ J^1)) hi
  have hx' : x ∈ J := by simpa using J.add_mem (hle hx) ha
  have hy' : y ∈ J := by simpa using J.add_mem (hle hy) hb
  obtain ⟨r,s,hs,hr',hs'⟩ := jacobian_row (Ideal.Quotient.mk J) f
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx') (Ideal.Quotient.eq_zero_iff_mem.mpr hy')
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha) (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have hr : r ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
    (hr'.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h₁))
  have ht : s ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
    (hs'.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h₂))
  rw [← sub_add_sub_cancel (value f x y) (value f a b) d,hs]
  exact (J^(n+1+1) ⊔ I).add_mem
    ((J^(n+1+1) ⊔ I).add_mem (elevated I J _ hx hr) (elevated I J _ hy ht))
    (Ideal.mem_sup_right h)

lemma finite_control (φ : R →+* k) (I : Ideal R) (hfg : I.FG)
    (hsmall : ∀ x, φ x = 0 → x ∈ I.radical)
    {s : Set R} (hs : s.Finite) (ht : ∀ x ∈ s, φ x = 0) :
    ∃ J : Ideal R, I ≤ J ∧ (∀ x ∈ s, x ∈ J) ∧ ∃ n : ℕ, J^n ≤ I := by
  let J := Ideal.span s ⊔ I
  have hle : J ≤ I.radical := sup_le
    (Ideal.span_le.mpr fun x hx => hsmall x (ht x hx)) Ideal.le_radical
  exact ⟨J,le_sup_right,fun _ hx => Ideal.mem_sup_left (Ideal.subset_span hx),
    Ideal.exists_pow_le_of_le_radical_of_fg hle ((Submodule.fg_span hs).sup hfg)⟩

/-- A simultaneous iteration at one value of the free parameter. -/
theorem converge (φ : R →+* k) (I : Ideal R) (hfg : I.FG)
    (hsmall : ∀ x, φ x = 0 → x ∈ I.radical)
    (f g : R[X][X]) {a b : R} (ha : φ a = 0) (hb : φ b = 0)
    (hf : φ (dx f) = 0 ∧ φ (dy f) = 0) (hg : φ (dx g) = 0 ∧ φ (dy g) = 0)
    (pf : value f a b - a ∈ I) (pg : value g a b - b ∈ I)
    (x y : ℕ → R) (hx : φ (x 0) = 0) (hy : φ (y 0) = 0)
    (stepx : ∀ n, x (n+1) = value f (x n) (y n))
    (stepy : ∀ n, y (n+1) = value g (x n) (y n)) :
    ∃ N : ℕ, ∀ n ≥ N, x n-a ∈ I ∧ y n-b ∈ I := by
  let s : Set R := {a,b,x 0,y 0,dx f,dy f,dx g,dy g}
  have hs : s.Finite := by simp [s]
  have ht : ∀ z ∈ s, φ z = 0 := by
    simp [s,ha,hb,hx,hy,hf.1,hf.2,hg.1,hg.2]
  obtain ⟨J,hI,hJ,N,hN⟩ := finite_control φ I hfg hsmall hs ht
  simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff,forall_eq_or_imp,forall_eq] at hJ
  obtain ⟨aJ,bJ,xJ,yJ,fx,fy,gx,gy⟩ := hJ
  have bound (n : ℕ) : x n-a ∈ J^(n+1) ⊔ I ∧ y n-b ∈ J^(n+1) ⊔ I := by
    induction n with
    | zero =>
      rw [Nat.zero_add,pow_one]
      exact ⟨Ideal.mem_sup_left (J.sub_mem xJ aJ),Ideal.mem_sup_left (J.sub_mem yJ bJ)⟩
    | succ n ih =>
      rw [stepx,stepy]
      exact ⟨improves I J hI n f aJ bJ fx fy ih.1 ih.2 pf,
        improves I J hI n g aJ bJ gx gy ih.1 ih.2 pg⟩
  refine ⟨N,fun n hn => ?_⟩
  have hl : J^(n+1) ⊔ I ≤ I := sup_le
    ((Ideal.pow_le_pow_right (by omega : N ≤ n+1)).trans hN) le_rfl
  exact ⟨hl (bound n).1,hl (bound n).2⟩

end Implicit
end Turns.ReversalMixed
