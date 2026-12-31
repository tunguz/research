import Turns.ReversalMixedQuadraticLocalization
import Turns.ReversalMixedQuadraticWeighted

/-!
# The actual common-group moving double pole

The integral family used here is −2 times the undifferentiated logarithm
in degree two in the common amplitude. Its integrality follows by marking
that amplitude and applying its Euler derivative. Clearing the moving
denominator twice removes the common pole from this family. Projection
and reindexing then give an exact recurrence and integral amplitudes.
-/

noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Decay Decay.PoleGroup PowerSeries QPower

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : ℚ} {x : RepeatScaled c K} {e t : integers K}

private theorem lifted (x : RepeatScaled c K) (e t : integers K) :
    ∃ z : ℕ → ℕ → (integers K)⟦X⟧, ∀ j k,
      PowerSeries.map (integers K).subtype (z j k) =
        C ((integers K).subtype (-2)) *
          rows (x.M:K) x.B ((integers K).subtype 1) e t j k := by
  choose f hf using fun j k =>
    Projection.Mixed.row_two_lift (integers K).subtype x.M x.B 1 e t k j
  refine ⟨fun j k => -f j k,fun j k => ?_⟩
  rw [map_neg,hf,map_neg,map_ofNat,map_neg,map_ofNat,neg_mul]
  rfl

private theorem plus_away (h₃ : ‖(3:K)‖ < 1) (hb : residue x.B ≠ 0)
    (hc : residue x.M-residue x.B ≠ 0) :
    PoleGroup.factor (x.M+x.B) ∈ (ofResidue residue unit_lift hc).away := by
  let _ := residue_char h₃
  apply factor_away
  rw [map_add]
  intro he
  have h : 2 * residue x.B = 0 := by linear_combination he
  have h3 : (3:ClosedResidue K) = 0 := by simpa using CharP.cast_eq_zero _ 3
  have h2 := (mul_eq_zero.mp h).resolve_right hb
  have : (1:ClosedResidue K) = 0 := by linear_combination h3 - h2
  exact one_ne_zero this

private theorem euler_projected (hc : residue x.M-residue x.B ≠ 0)
    (D : LeadingFamily x (p x) 1 e t)
    {z : (integers K)⟦X⟧} (j k : ℕ)
    (hz : PowerSeries.map (integers K).subtype z =
      C ((integers K).subtype (-2)) * rows (x.M:K) x.B ((integers K).subtype 1) e t j k)
    (ha : z ∈ (ofResidue residue unit_lift hc).split.ambient) (n : ℕ) :
    (n:K) * (integers K).subtype (coeff n (proj hc z)) =
      -2 * (integers K).subtype (coeff n (proj hc (D.j (2,j,k) 2))) := by
  let i : Multi := (2,j,k)
  let G := ofResidue residue unit_lift hc
  let φ := (integers K).subtype
  have hD : euler z = C (-2) * D.j i 2 := by
    apply PowerSeries.map_injective φ (integers K).subtype_injective
    ext1 m
    rw [coeff_map,euler_coeff,map_mul,map_natCast,← coeff_map,map_mul,map_C,coeff_C_mul]
    dsimp only [φ]
    rw [hz, coeff_C_mul, D.euler i 2 (by decide), D.actual i 2]
    change (m:K) * (φ (-2) * coeff m (rows (x.M:K) x.B (φ 1) e t j k)) =
      φ (-2) * coeff m (euler (rows (x.M:K) x.B (φ 1) e t j k))
    rw [euler_coeff]
    ring
  have hi := (D.sector i).ambient residue unit_lift hc
  have he := G.part_euler ha
  change G.split.part (euler z) = euler (G.split.part z) at he
  rw [hD,G.part_C_mul _ hi.2.1] at he
  have h := congrArg (coeff n) he.symm
  rw [euler_coeff,coeff_C_mul] at h
  simpa only [φ,proj,G,i,map_mul,map_neg,map_ofNat,map_natCast] using congrArg φ h


variable [CompleteSpace K]

/-- The actual quadratic order of the projected pair sector has exactly
the moving form needed by the cubic comparison. -/
theorem quadratic (h₃ : ‖(3:K)‖ < 1) (hb : residue x.B ≠ 0)
    (hc : residue x.M-residue x.B ≠ 0) (D : LeadingFamily x (p x) 1 e t) :
    Quadratic D hc := by
  let φ := (integers K).subtype
  let G := ofResidue residue unit_lift hc
  obtain ⟨z,hz⟩ := lifted x e t
  obtain ⟨hu,hr⟩ := descent φ (integers K).subtype_injective x.M x.B 1 e t (-2) z hz
  have hp := plus_away h₃ hb hc
  have hm : PoleGroup.factor (x.M-x.B) ∈ G.pole := factor_mem residue unit_lift hc (map_sub _ _ _)
  have ha (j k : ℕ) : z j k ∈ G.split.ambient := by
    obtain ⟨m,h⟩ := hu j k
    refine G.ambient_iff.mpr ⟨_,G.pole.pow_mem hm m,_,G.away.pow_mem hp m,?_⟩
    simpa only [Reversal.ProjectionMoments.Pole.D, show (2:ℕ) ≠ 0 by decide,
      ite_false, show (2:ℕ)-1 = 1 by rfl, Nat.cast_one, pow_one, one_mul, mul_pow] using h
  have hs (j k : ℕ) : step (x.M-x.B) x.M (step (x.M-x.B) x.M z) j k ∈ G.split.right := by
    obtain ⟨m,h⟩ := hr j k
    exact G.right_iff.mpr ⟨_,G.away.pow_mem hp m,h⟩
  obtain ⟨u,v,d,h⟩ := weighted_sum hc _
    (recurrence _ _ (X_away residue unit_lift hc) ha hs)
  refine ⟨u,v,d,fun n => ?_⟩
  rw [euler_coeff,map_mul,map_natCast]
  have hinj : Function.Injective (fun jk : ℕ × ℕ => ((2,jk) : Multi)) :=
    fun _ _ e => congrArg Prod.snd e
  apply (hinj.hasSum_iff ?_).mp
  · apply (((h n).mul_left (n:K)).mul_left ((p x:K)^2)).congr_fun
    rintro ⟨j,k⟩
    dsimp only [Function.comp_apply, lines]
    rw [ite_eq_left rfl, ← euler_projected hc D j k (hz j k) (ha j k)]
    simp only [mass,amplitude,map_pow,map_mul,proj,ValuationSubring.subtype_apply]
    ring
  · rintro ⟨i,j,k⟩ he
    exact ite_eq_right (fun h => he ⟨(j,k),Prod.ext h.symm rfl⟩)

end Turns.ReversalMixed
