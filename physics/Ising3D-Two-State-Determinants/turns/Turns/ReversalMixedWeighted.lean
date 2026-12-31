import Turns.ReversalMixedTail
import Turns.ReversalPolesLeading

/-!
# Cubic comparison via the full weighted sum

After the quadratic summands have been grouped into the moving pole,
the strict leading comparison at the cubic scale takes place on integral
Euler coefficients and uses the whole infinite series.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Projection Decay.PoleGroup PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} {x : RepeatScaled c K} {e t : integers K}

def proj (hc : residue x.M-residue x.B ≠ 0) :=
  (ofResidue residue unit_lift hc).split.part

/-- Only the quadratic summands of the common projection are prescribed.
The factor -2 is absorbed in a,b. -/
def Quadratic (D : LeadingFamily x (p x) 1 e t) (hc : residue x.M-residue x.B ≠ 0) : Prop :=
  ∃ a b d : integers K, ∀ n : ℕ,
    HasSum (fun i : Multi => if i.1 = 2 then
      mass x (p x) i * (-2 * (integers K).subtype (coeff n (proj hc (D.j i 2)))) else 0)
    ((p x:K)^2 * (integers K).subtype (coeff n (euler (moving a b d))))

variable [CompleteSpace K]

theorem weighted_common (hb : residue x.B ≠ 0) (hc : residue x.M-residue x.B ≠ 0)
    (hp : p x ≠ 0) (D : LeadingFamily x (p x) 1 e t)
    (h : Quadratic D hc)
    (h3 : residue (coeff 3 (proj hc (D.z (face 3)))) = 8) :
    CommonSeries residue (p x) := by
  have hz : residue (p x) = 0 := by rw [p,map_sub,x.d_eq,sub_self]
  have hs (n : ℕ) (hn : 0 < n) :
      HasSum (fun i => mass x (p x) i * (integers K).subtype (coeff n (D.z i)))
        (((c:K)/2) * Pressure.z (2*n) * x.y^n) := by
    have hi := D.trace n hn
    rw [x.rows.equation _ (by omega)] at hi
    rw [x.y_eq,div_pow,← pow_mul]
    convert hi using 1
    ring
  have hint : ∀ a, ‖(integers K).subtype a‖ ≤ 1 := fun a => a.property
  let S := SectorSeries.ofTraces (integers K).subtype residue unit_lift hint
    (w := amplitude x (p x)) x.y_small (mass_vanish x hz) D.sector D.divided hs
  obtain ⟨a,b,d,hq⟩ := h
  let u := euler (moving a b d)
  let f := fun n (i : Multi) => if i.1 = 2 then 0 else coeff n (proj hc (D.z i))
  have htail (n : ℕ) : HasSum
      (fun i => mass x (p x) i * (integers K).subtype (f n i))
      (-((p x:K)^2 * (integers K).subtype (coeff n u))) := by
    have ht := (S.vanishes hc n).sub (hq n)
    rw [zero_sub] at ht
    refine ht.congr_fun fun i => ?_
    dsimp only [f]
    split
    next hi =>
      have he := S.common_eq hb hc i (D.zero i 3 (by decide) (by omega)) n
      rw [map_zero,mul_zero,he]
      exact (sub_self _).symm
    next => rw [sub_zero]; rfl
  have hzero (n : ℕ) (i : Multi) (hi : i ≠ face 3)
      (hw : ‖mass x (p x) (face 3)‖ ≤ ‖mass x (p x) i‖) : f n i = 0 := by
    have hl := small_mass x hp hz hi hw
    dsimp only [f]
    split
    · rfl
    next hi' =>
      have he : component (integers K).subtype residue unit_lift hc n (D.z i) =
          -2 * component (integers K).subtype residue unit_lift hc n (D.j i 2) :=
        S.common_eq hb hc i (D.zero i 3 (by decide) hl) n
      rw [D.zero i 2 (by decide) (by omega),component,component,
        part_away _ (AddSubgroup.zero_mem _),map_zero,map_zero,mul_zero] at he
      apply (integers K).subtype_injective
      rw [map_zero]
      exact he
  have hn : (p x:K) ≠ 0 := fun e => hp (Subtype.ext e)
  have hrow (n : ℕ) := integral_tail (u := coeff n u) (f := f n)
    hn (mass_face x (p x) 3) (hzero n) (htail n)
  choose V hV hr using hrow
  refine ⟨a,b,d,mk V,?_,?_⟩
  · ext1 n
    rw [map_add,coeff_C_mul,coeff_mk,map_zero]
    exact hV n
  · rw [coeff_mk,hr]
    exact h3

end Turns.ReversalMixed
