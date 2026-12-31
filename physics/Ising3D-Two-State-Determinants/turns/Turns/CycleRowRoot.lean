import Turns.GaugePermutation
import Turns.WalkSpin
import Turns.CubeSites

/-!
# Rooting every cyclic trace at one ray

All four transition matrices are held fixed. A cyclic permutation of the
axes and a change of two axis signs suffice to carry the first ray to
any other ray without changing an entry. The identity is integral and
holds even in characteristics two and three, without division by six.
-/

namespace Turns.CycleRow
open Walk

private def send (u : Ray) : Cube.G :=
  Cube.liftAxes (Equiv.addRight u.1) * (if u.2 then 1 else Cube.flip 1)

private theorem send_root : ∀ u : Ray, Cube.rayPerm (send u) (0, true) = u := by
  decide +kernel

private theorem preserves : ∀ u v w : Ray,
    (Cube.rayPerm (send u) w).1 = (Cube.rayPerm (send u) v).1 + 1 ↔
    w.1 = v.1 + 1 := by
  decide +kernel

variable {R : Type*} [CommRing R] (A C M N : Mat R)

omit [CommRing R] in
private theorem preserves_rule (u v w : Ray) :
    rule A C (cyclicTurns M N) v w =
      rule A C (cyclicTurns M N) (Cube.rayPerm (send u) v) (Cube.rayPerm (send u) w) := by
  have h : rev (Cube.rayPerm (send u) v) = Cube.rayPerm (send u) (rev v) :=
    (Cube.rotate_rev _ _).symm
  simp only [rule, h, (Cube.rayPerm (send u)).injective.eq_iff, cyclicTurns, preserves]

private theorem chain_eq (u v w : Ray) (zs : List Ray) :
    Spin.chain (rule A C (cyclicTurns M N)) v w zs =
      Spin.chain (rule A C (cyclicTurns M N)) (Cube.rayPerm (send u) v)
        (Cube.rayPerm (send u) w) (zs.map (Cube.rayPerm (send u))) := by
  induction zs generalizing v with
  | nil => exact preserves_rule A C M N u v w
  | cons z zs ih =>
    rw [Spin.chain, List.map_cons, Spin.chain, preserves_rule A C M N u v z, ih]

theorem walkBlock_rooted (n : ℕ) (u : Ray) :
    (walkBlock (rule A C (cyclicTurns M N)) n u u 0).trace =
      (walkBlock (rule A C (cyclicTurns M N)) n (0, true) (0, true) 0).trace := by
  have h := walkBlock_trace_equiv (T := rule A C (cyclicTurns M N))
    (T' := rule A C (cyclicTurns M N)) (Cube.rayPerm (send u)) _
    (Cube.step_rayPerm (send u)) (0, true)
    (fun zs => congrArg Matrix.trace (chain_eq A C M N u _ _ zs)) n
  rw [send_root] at h
  exact h.symm

theorem moment_rooted (n : ℕ) :
    moment (rule A C (cyclicTurns M N)) n =
      6 * (walkBlock (rule A C (cyclicTurns M N)) n (0, true) (0, true) 0).trace := by
  rw [moment_walkBlock]
  apply Eq.trans (b := ∑ _ : Ray, (walkBlock (rule A C (cyclicTurns M N))
    n (0, true) (0, true) 0).trace)
  · exact Finset.sum_congr rfl (fun u _ => walkBlock_rooted A C M N n u)
  · norm_num [Ray, Finset.sum_const, nsmul_eq_mul]

end Turns.CycleRow
