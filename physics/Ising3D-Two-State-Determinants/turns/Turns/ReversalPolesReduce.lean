import Turns.ReversalPolesInputs
import Turns.ReversalPolesScale
import Turns.ReversalPolesVal
import Turns.ReversalPolesCharts
import Turns.CycleScaleNorm

/-! # From a number-field solution to the two strata or seven isolated residues

The unit calculation uses the rational scalar modulo nine. At a pole, the
divided row can be used with right side zero. At unit scale with a nonunit
multiplier Q, this row is not assumed to vanish.
-/

noncomputable section
namespace Turns.Reversal.Poles
open Walk MvPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {F : Type*} [Field F] [CharP F 3]
variable {U : ZPoly} {R : ℕ → Poly} {Q : ℚ} {s : K} {A B D : Mat K}

def evalZ {O : Type*} [CommRing O] (p : Pt O) : ZPoly →+* O :=
  eval₂Hom (Int.castRingHom O) p

section Generic
variable {O : Type*} [CommRing O]

theorem evalZ_map {L : Type*} [CommRing L] (φ : O →+* L) (p : Pt O) (f : ZPoly) :
    φ (evalZ p f) = evalZ (φ ∘ p) f := by
  rw [evalZ,evalZ,map_eval₂Hom]
  exact eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl

theorem Decoded.eval (h : Decoded U R) (ρ : O →+* F) (p : Pt O) {n : ℕ} (hn : active n) :
    atP (ρ ∘ p) (row R n) ^ Residue.rootExponent n =
      ρ (evalZ p (if n = 18 then U else reduced n)) := by
  rw [← map_pow, h.roots n hn, evalZ_map]
  unfold atP evalZ
  change eval₂ (Residue.embed F) (ρ ∘ p) (MvPolynomial.map _ _) =
    eval₂ (Int.castRingHom F) (ρ ∘ p) _
  rw [eval₂_map]
  rw [RingHom.ext_int ((Residue.embed F).comp (Int.castRingHom (ZMod 3))) (Int.castRingHom F)]

theorem Decoded.eval_divided (h : Decoded U R) (p : Pt O) :
    3 * evalZ p U = evalZ p (reduced 18) - evalZ p (reduced 6) ^ 3 := by
  simpa only [map_ofNat,map_mul,map_sub,map_pow] using congrArg (evalZ p) h.divided

end Generic

/-- The coordinates of the scaled matrix triple are integral, though the
individual matrix entries need not be integral. -/
def Represents (p : Pt (integers K)) (A B D : Mat K) : Prop :=
  (integers K).subtype ∘ p = compressed A B D

theorem Represents.trace {p : Pt (integers K)} (he : Represents p A B D)
    (h : Rows Q s A B D) (n : ℕ) (hn : 0 < n) :
    (integers K).subtype (evalZ p (reduced n)) = (Q : K) * Pressure.z n * s ^ n := by
  rw [evalZ_map, he]
  exact h.equation n hn

omit [CharZero K] in
theorem norm_sub_eq (ρ : integers K →+* F) (hρ : ∀ r, ρ r = 0 ↔ ‖(r : K)‖ < 1)
    (x : integers K) (z : ℤ) (h : ‖(integers K).subtype x - (z : K)‖ < 1) :
    ρ x = Residue.embed F (z : ZMod 3) := by
  rw [map_intCast, ← map_intCast ρ, ← sub_eq_zero, ← map_sub, hρ]
  change ‖(integers K).subtype (x - ↑z)‖ < 1
  rwa [map_sub, map_intCast]

/-- No bounds on the ramification of K are needed. -/
theorem ordinary_of_rows (h₃ : ‖(3 : K)‖ < 1)
    (ρ : integers K →+* F) (hρ : ∀ r, ρ r = 0 ↔ ‖(r : K)‖ < 1)
    (hc : Primary R) (hd : Decoded U R) (hs : s = 1 ∨ ‖s‖ < 1)
    {p : Pt (integers K)} (he : Represents p A B D) (ht : Rows Q s A B D) :
    Ordinary R (ρ ∘ p) := by
  let t (n : ℕ) := (integers K).subtype (evalZ p (reduced n))
  let u := (integers K).subtype (evalZ p U)
  have ht' : ∀ n, 4 ≤ n → t n = (Q : K) * Pressure.z n * s ^ n :=
    fun n hn => he.trace ht n (by omega)
  have hu : 3 * u = t 18 - t 6 ^ 3 := by
    simpa only [map_mul,map_sub,map_ofNat,map_pow] using
      congrArg (integers K).subtype (hd.eval_divided p)
  have h4 : ‖t 4‖ ≤ 1 := (evalZ p (reduced 4)).property
  rcases valuation_split h₃ Q s hs t u ht' hu h4 with
    ⟨_,_,q,hq,hqT,hqU⟩ | ⟨_,hz⟩ | ⟨_,hz,hzu⟩
  · exfalso
    apply unit_false hc hq (p := ρ ∘ p)
    intro n hn _
    rw [hd.eval ρ p hn,rhs]
    split
    next h => exact norm_sub_eq ρ hρ _ _ hqU
    next h => exact norm_sub_eq ρ hρ _ _ (hqT n hn.1)

  · intro n hn he'
    apply (pow_eq_zero_iff (by unfold Residue.rootExponent; split <;> decide :
      Residue.rootExponent n ≠ 0)).mp
    rw [hd.eval ρ p hn,ite_eq_right he',hρ]
    exact hz n hn.1
  · apply pole_zero hc
    intro n hn hn'
    have hgt : 4 < n := lt_of_le_of_ne hn.1 (Ne.symm (hn'.resolve_left (by simp)))
    rw [hd.eval ρ p hn,rhs_zero,map_zero,hρ]
    split
    · exact hzu
    · exact hz n hgt

/-- Common scale for all orders with at least one unit at every genuine pole. -/
structure Normalized (Q : ℚ) (s : K) (A B D : Mat K) (p : Pt (integers K)) : Prop where
  nonzero : s ≠ 0
  scale : s = 1 ∨ (‖s‖ < 1 ∧ ∃ j, ‖(p j : K)‖ = 1)
  repr : Represents p A B D
  eq : Rows Q s A B D

theorem normalize [IsAlgClosed K] {q : ℚ} (hq : q ≠ 0) (hu : UniformOver q) :
    ∃ (s : K) (A B D : Mat K) (p : Pt (integers K)), Normalized (-2/q) s A B D p := by
  obtain ⟨A,B,D,hm⟩ := embed_solution (K := K) hu
  obtain ⟨s,hs,hp,hs'⟩ := exists_scale (compressed A B D)
  let p : Pt (integers K) := fun j => ⟨s ^ weight j * compressed A B D j,hp j⟩
  refine ⟨s,s • A,s • B,s • D,p,hs,hs',?_,scaled_solution hq hm s⟩
  exact funext fun j => (compressed_scale s A B D j).symm

theorem Normalized.classify (h₃ : ‖(3 : K)‖ < 1)
    (ρ : integers K →+* F) (hρ : ∀ r, ρ r = 0 ↔ ‖(r : K)‖ < 1)
    (hc : Primary R) (hd : Decoded U R) (hh : OrdinaryHomogeneous R) (hj : ChartChecks R)
    {p : Pt (integers K)} (h : Normalized Q s A B D p) :
    Stratum1 (ρ ∘ p) ∨ Stratum2 (ρ ∘ p) ∨ Isolated (ρ ∘ p) :=
  (ordinary_of_rows h₃ ρ hρ hc hd (h.scale.imp_right And.left) h.repr h.eq).classify hh hj

/-- The local reduction for a solution at a rational nonzero multiplier. -/
theorem ternary {q : ℚ} (hq : q ≠ 0) (hu : UniformOver q)
    (hc : Primary R) (hd : Decoded U R) (hh : OrdinaryHomogeneous R) (hj : ChartChecks R) :
    ∃ (s : ℂ_[3]) (A B D : Mat ℂ_[3]) (p : Pt (integers ℂ_[3])),
      Normalized (-2/q) s A B D p ∧
        (Stratum1 (residue ∘ p) ∨ Stratum2 (residue ∘ p) ∨ Isolated (residue ∘ p)) := by
  let _ := residue_char CycleScale.norm_three
  obtain ⟨s,A,B,D,p,h⟩ := normalize (K := ℂ_[3]) hq hu
  exact ⟨s,A,B,D,p,h,h.classify CycleScale.norm_three residue valnorm_lt hc hd hh hj⟩

end Turns.Reversal.Poles
