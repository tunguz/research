import Turns.ReversalSharedTable

/-!
# Reducing the exact shared table at the second scale

All calculations on the edge θ = 0 are polynomial operations in an arbitrary
field of characteristic three. The finite filters are evaluated by the kernel.
-/
noncomputable section
namespace Turns.Reversal.Shared
open Ux (Mon)
open Poles

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_homEval (f : R →+* S) (θ D E r i : R) (k : ℕ) :
    f (homEval θ D E r i k) = homEval (f θ) (f D) (f E) (f r) (f i) k := by
  simp only [homEval, map_list_sum, List.map_map, Function.comp_def, term, map_mul,
    map_pow, map_intCast, map_sub, map_ofNat]
  rfl

private def keep (m : Mon) : Option Mon :=
  if m.t = 0 ∧ m.c % 3 ≠ 0 then some {m with c := m.c % 3} else none

section Field
variable {F : Type*} [Field F] [CharP F 3]

private theorem filtered (D E r i : F) (k : ℕ) (p : List Mon) :
    (p.map (term 0 D E r i k)).sum =
      ((p.filterMap keep).map (term 0 D E r i k)).sum := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]
    have hm : (m.c : F) = (↑(m.c % 3) : F) :=
      (CharP.intCast_eq_intCast F 3).mpr (Int.mod_modEq m.c 3).symm
    by_cases ht : m.t = 0
    · by_cases hc : m.c % 3 = 0
      · have hz : (m.c : F) = 0 := by rw [hm, hc, Int.cast_zero]
        simp [keep, hc, term, hz]
      · simp only [keep, ht, hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          List.map_cons, List.sum_cons]
        congr 1
        change (m.c:F) * _ * _ * _ * _ * _ = (↑(m.c%3):F) * _ * _ * _ * _ * _
        rw [hm]
        simp [ht, edeg]
    · simp [keep, ht, term]
set_option maxHeartbeats 4000000

private def b4 : List Mon := [⟨2,0,0,0,0,2⟩,⟨2,0,0,4,0,0⟩,⟨1,1,0,2,0,0⟩]
private theorem edge4 : (Ub.raw 0).filterMap keep = b4 := by decide +kernel
private theorem boundary4 (D E r i : F) :
    homEval 0 D E r i 0 = v4 D E (r^2) i := by
  rw [homEval, filtered, edge4]
  norm_num [b4, term, edeg, v4]
  rw [←sub_eq_zero]
  ring_nf
  reduce_mod_char!

private def b6 : List Mon := [⟨1,0,0,0,0,3⟩]
private theorem edge6 : (Ub.raw 1).filterMap keep = b6 := by decide +kernel
private theorem boundary6 (D E r i : F) :
    homEval 0 D E r i 1 = i^3 := by
  rw [homEval, filtered, edge6]
  norm_num [b6, term, edeg]

private def b8 : List Mon := [⟨2,0,0,0,0,2⟩,⟨1,0,0,4,0,0⟩,⟨2,3,0,2,0,0⟩,⟨1,0,0,0,0,3⟩,⟨1,0,0,2,0,2⟩,⟨1,0,0,2,0,3⟩,⟨2,0,0,4,0,1⟩,⟨2,0,0,4,0,2⟩,⟨1,1,0,0,0,3⟩,⟨1,1,0,2,0,2⟩]
private theorem edge8 : (Ub.raw 2).filterMap keep = b8 := by decide +kernel
private theorem boundary8 (D E r i : F) :
    homEval 0 D E r i 2 = v8 D E (r^2) i := by
  rw [homEval, filtered, edge8]
  norm_num [b8, term, edeg, v8]
  rw [←sub_eq_zero]
  ring_nf
  reduce_mod_char!

private def b10 : List Mon := [⟨2,0,0,2,0,1⟩,⟨1,1,0,0,0,2⟩,⟨2,1,0,4,0,0⟩,⟨2,3,0,0,0,2⟩,⟨1,3,0,4,0,0⟩,⟨1,4,0,2,0,0⟩,⟨2,0,0,0,0,3⟩,⟨2,0,0,2,0,2⟩,⟨2,0,0,2,0,3⟩,⟨2,0,0,2,0,4⟩,⟨2,0,0,4,0,1⟩,⟨1,0,0,4,0,2⟩,⟨2,0,0,6,0,1⟩,⟨2,0,0,6,0,2⟩,⟨1,1,0,0,0,3⟩,⟨2,1,0,0,0,4⟩,⟨2,1,0,2,0,2⟩,⟨1,2,0,0,0,3⟩,⟨2,2,0,2,0,2⟩]
private theorem edge10 : (Ub.raw 3).filterMap keep = b10 := by decide +kernel
private theorem boundary10 (D E r i : F) :
    homEval 0 D E r i 3 = v10 D E (r^2) i := by
  rw [homEval, filtered, edge10]
  norm_num [b10, term, edeg, v10]
  rw [←sub_eq_zero]
  ring_nf
  reduce_mod_char!

private def b12 : List Mon := [⟨2,0,0,0,0,3⟩,⟨2,0,0,0,0,6⟩,⟨2,0,0,6,0,0⟩,⟨2,0,0,6,0,3⟩,⟨2,0,0,12,0,0⟩,⟨2,3,0,0,0,3⟩,⟨1,3,0,6,0,0⟩]
private theorem edge12 : (Ub.raw 4).filterMap keep = b12 := by decide +kernel
private theorem boundary12 (D E r i : F) :
    homEval 0 D E r i 4 = (v12 D E (r^2) i)^3 := by
  rw [homEval, filtered, edge12]
  norm_num [b12, term, edeg, v12]
  rw [←sub_eq_zero]
  ring_nf
  reduce_mod_char!

private def b14 : List Mon := [⟨1,3,0,0,0,2⟩,⟨2,3,0,4,0,0⟩,⟨2,6,0,2,0,0⟩,⟨2,0,0,0,0,5⟩,⟨1,0,0,0,0,7⟩,⟨1,0,0,2,0,2⟩,⟨2,0,0,2,0,4⟩,⟨1,0,0,2,0,5⟩,⟨2,0,0,2,0,6⟩,⟨1,0,0,4,0,4⟩,⟨1,0,0,4,0,5⟩,⟨1,0,0,6,0,0⟩,⟨2,0,0,6,0,3⟩,⟨2,0,0,6,0,4⟩,⟨2,0,0,8,0,1⟩,⟨1,0,0,8,0,2⟩,⟨2,0,0,10,0,1⟩,⟨2,0,0,10,0,2⟩,⟨2,1,0,0,0,3⟩,⟨1,1,0,0,0,4⟩,⟨2,1,0,0,0,6⟩,⟨1,1,0,2,0,4⟩,⟨2,1,0,2,0,5⟩,⟨1,1,0,4,0,3⟩,⟨2,1,0,6,0,0⟩,⟨2,1,0,6,0,1⟩,⟨1,1,0,6,0,2⟩,⟨1,1,0,8,0,1⟩,⟨1,1,0,8,0,2⟩,⟨1,2,0,0,0,5⟩,⟨1,2,0,2,0,4⟩,⟨1,2,0,4,0,3⟩,⟨2,2,0,6,0,1⟩,⟨2,2,0,6,0,2⟩,⟨2,3,0,0,0,3⟩,⟨2,3,0,2,0,2⟩,⟨2,3,0,2,0,3⟩,⟨1,3,0,4,0,1⟩,⟨1,3,0,4,0,2⟩,⟨2,3,0,8,0,0⟩,⟨2,4,0,0,0,3⟩,⟨2,4,0,2,0,2⟩]
private theorem edge14 : (Ub.raw 5).filterMap keep = b14 := by decide +kernel
private theorem boundary14 (D E r i : F) :
    homEval 0 D E r i 5 = v14 D E (r^2) i := by
  rw [homEval, filtered, edge14]
  norm_num [b14, term, edeg, v14]
  rw [←sub_eq_zero]
  ring_nf
  reduce_mod_char!

end Field

theorem Tables.boundary {K : Type*} [NormedField K] [IsUltrametricDist K]
    (tables : Tables K) (h₃ : ‖(3 : K)‖ < 1) : BoundaryData K := by
  let _ := residue_char h₃
  intro θ hθ hθ1 D E r i
  let t : integers K := ⟨θ,hθ1.le⟩
  refine ⟨homEval t D E r i, ?_, ?_⟩
  · have zt : residue t = 0 := (valnorm_lt t).mpr hθ1
    constructor <;> rw [map_homEval, zt]
    · exact boundary4 _ _ _ _
    · exact boundary6 _ _ _ _
    · exact boundary8 _ _ _ _
    · exact boundary10 _ _ _ _
    · exact boundary12 _ _ _ _
    · exact boundary14 _ _ _ _
  · intro k hk
    rw [tables θ _ _ _ _ hθ k (by omega), ← ValuationSubring.subtype_apply, map_homEval]
    rfl

end Turns.Reversal.Shared
