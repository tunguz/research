import Turns.SeedWalk
import Mathlib.Data.Fintype.Basic

/-! # Symmetry of the two diagonal channels

The signed coordinate permutation `(x,y,z) ↦ (z,-y,-x)` sends each allowed
scalar transition for `sBits` to the corresponding transition for `qBits`.
The list of paths need only agree up to order, since the incoming rays are
enumerated in a fixed order in each channel.
-/

namespace Turns.Seed

def rayPerm : Ray → Ray
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 0
  | 5 => 1

def sitePerm (p : Site) : Site := (p.2.2, -p.2.1, -p.1)

theorem allowed_rayPerm (u v : Ray) :
    allowed qBits (rayPerm u) (rayPerm v) = allowed sBits u v := by
  decide +revert

theorem move_rayPerm (u : Ray) (p : Site) :
    move (rayPerm u) (sitePerm p) = sitePerm (move u p) := by
  fin_cases u <;> simp [move, sitePerm, rayPerm] <;> omega

theorem rayPerm_injective : Function.Injective rayPerm := by
  intro i j
  decide +revert

theorem sitePerm_injective : Function.Injective sitePerm := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp [sitePerm]
  tauto

theorem incoming_rayPerm (v : Ray) :
    (incoming qBits (rayPerm v)).Perm ((incoming sBits v).map rayPerm) := by
  have h : ([0, 1, 2, 3, 4, 5] : List Ray).Perm
      ([0, 1, 2, 3, 4, 5].map rayPerm) := by decide
  have hh := h.filter (fun u => allowed qBits u (rayPerm v))
  rw [List.filter_map] at hh
  simpa only [incoming, Function.comp_def, allowed_rayPerm] using hh

theorem paths_rayPerm (i : Ray) (n : ℕ) (v : Ray) :
    (paths qBits (rayPerm i) n (rayPerm v)).Perm ((paths sBits i n v).map sitePerm) := by
  induction n generalizing v with
  | zero =>
    by_cases h : i = v <;> simp [paths, rayPerm_injective.eq_iff, h, sitePerm]
  | succ n ih =>
    rw [paths, paths, List.map_flatMap]
    refine ((incoming_rayPerm v).flatMap_right _).trans ?_
    rw [List.flatMap_map]
    refine List.Perm.flatMap_left _ (fun u _ => ?_)
    refine ((ih u).map (move (rayPerm u))).trans ?_
    simp only [List.map_map, Function.comp_def, move_rayPerm]
    exact List.Perm.refl _

theorem trace_eq (n : ℕ) : trace qBits n = trace sBits n := by
  have hd (i : Ray) :
      (paths qBits (rayPerm i) n (rayPerm i)).count (0,0,0) =
        (paths sBits i n i).count (0,0,0) := by
    rw [(paths_rayPerm i n i).count_eq]
    exact List.count_map_of_injective _ sitePerm sitePerm_injective (0,0,0)
  simp only [trace, ← hd, rayPerm]
  ac_rfl

end Turns.Seed
