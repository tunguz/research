import Turns.AxisCheck
import Turns.AxisMixedExpr

/-! # Mixed-sign certificates using evaluation after the sixth equation -/
namespace Turns.Axis
open MvPolynomial

noncomputable def mixedIdeal (s : ℚ) (N : ℕ) : Ideal Poly :=
  Ideal.span {f | ∃ n k, 8 ≤ n ∧ n ≤ N ∧ Even n ∧ f = (mixedExpr s n k).eval}

def MixedCert (s : ℚ) (N D : ℕ) : Prop := target .mixed D ∈ mixedIdeal s N

theorem checked_mixed (s : ℚ) (n k N : ℕ) (g : Sparse.Poly) (m d : ℤ)
    (h₁ : 8 ≤ n) (h₂ : n ≤ N) (he : Even n) (hd : d ≠ 0)
    (h : Sparse.zero (Sparse.relation (mixedExpr s n k) g m d) = true) :
    Sparse.ev g ∈ mixedIdeal s N := by
  refine Sparse.member ?_ hd (Sparse.ev_zero _ h)
  apply Ideal.subset_span
  exact ⟨n,k,h₁,h₂,he,rfl⟩

def mixedTarget (D : ℕ) : Sparse.Poly :=
  [((fun | .x => 2 | .H => D/2-2 | _ => 0),1),
   ((fun | .y => 2 | .H => D/2-2 | _ => 0),-1),
   ((fun | .z => 1 | .H => D/2-2 | _ => 0),2)]

theorem ev_mixedTarget (D : ℕ) : Sparse.ev (mixedTarget D) = target .mixed D := by
  simp [Sparse.ev, mixedTarget, Sparse.evTerm, target, obstruction]
  ring

def mixedDifference (rows : List (Sparse.Poly × Sparse.Poly)) (D : ℕ) (den : ℤ) :=
  Sparse.combination rows ++ Sparse.scale (-den) (mixedTarget D)

theorem mixed_certificate (s : ℚ) (N D : ℕ) (den : ℤ) (rows : List (Sparse.Poly × Sparse.Poly))
    (hd : den ≠ 0) (hz : Sparse.zero (mixedDifference rows D den) = true)
    (mem : ∀ a ∈ rows, Sparse.ev a.1 ∈ mixedIdeal s N) :
    MixedCert s N D := by
  have h := Sparse.ev_zero _ hz
  rw [mixedDifference, Sparse.ev_append, Sparse.ev_scale, ev_mixedTarget, Int.cast_neg,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact Sparse.cancel hd (h ▸ Sparse.combination_mem mem)

theorem mixed_no_match {K : Type*} [Field K] [CharZero K]
    {s : ℚ} {N D : ℕ} {v : Var → K} {ℓ : K}
    (hs : s ≠ 0) (hN : 6 ≤ N) (hc : MixedCert s N D)
    (hm : Matches .mixed s N v ℓ) : False := by
  have h6 := hm.equation_zero hN (by decide : 4 ≤ 6) hN (by decide)
  have hv := (replacement_correct hs v h6).symm
  have hker : mixedIdeal s N ≤ RingHom.ker (aeval v : Poly →ₐ[ℚ] K) := by
    apply Ideal.span_le.mpr
    rintro p ⟨n,k,hn,hn',hn'',rfl⟩
    apply RingHom.mem_ker.mpr
    rw [eval_mixedExpr s n k v hv, hm.equation_zero hN (by omega) hn' hn'', mul_zero]
  have ht := RingHom.mem_ker.mp (hker hc)
  rw [target, map_mul, map_pow, aeval_X, hm.hH, one_pow, one_mul] at ht
  have h4 := hm.fourth_eq hN
  rw [fourth, map_mul, ht, mul_zero, mul_zero] at h4
  norm_num at h4

end Turns.Axis
