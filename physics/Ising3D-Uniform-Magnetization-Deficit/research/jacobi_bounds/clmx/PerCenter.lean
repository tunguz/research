import PerGeom
import PerWindow

/-! Each site where the lifted patch field is nonzero belongs to one
copy. In the surrounding window of that copy, the center is known
without choosing a fundamental domain. -/

namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem patch_center {m n r R : ℕ} [NeZero m] [NeZero n]
    (d : n ∣ m) (hr : r ≤ R) (hside : 2*(R+1) < n) (x : T n) (f : T n → ℝ)
    (hf : ∀ z, f z ≠ 0 → ∃ u ∈ box r, embed n x u = z) :
    ∃ ctr : T m → T m, (∀ z, f (proj d z) ≠ 0 → ctr z ∈ fiber d x) ∧
      (∀ y ∈ fiber d x, ∀ u ∈ box R, f (embed n x u) ≠ 0 → ctr (embed m y u) = y) ∧
      (∀ z, f (proj d z) ≠ 0 → ∃ u ∈ box r, embed m (ctr z) u = z) := by
  have aux (z : T n) : ∃ u : Site, f z ≠ 0 → u ∈ box r ∧ embed n x u = z := by
    by_cases h : f z ≠ 0
    · obtain ⟨u, hu⟩ := hf z h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => False.elim (h h')⟩
  choose off hoff using aux
  let ctr (z : T m) : T m := z - embed m 0 (off (proj d z))
  have recover (z : T m) : embed m (ctr z) (off (proj d z)) = z := by
    funext i
    simp [ctr, embed]
  refine ⟨ctr, ?_, ?_, ?_⟩
  · intro z hz
    apply mem_fiber.mpr
    have eq := congrArg (proj d) (recover z)
    rw [proj_embed] at eq
    have same := eq.trans (hoff _ hz).2.symm
    funext i
    exact add_right_cancel (show proj d (ctr z) i + (off (proj d z) i : ZMod n) =
      x i + (off (proj d z) i : ZMod n) from congrFun same i)
  · intro y hy u hu h
    have hpr : proj d (embed m y u) = embed n x u := by
      rw [proj_embed, mem_fiber.mp hy]
    have hu' : off (embed n x u) ∈ box R := by
      have hsmall := (hoff _ h).1
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hsmall ⊢
      intro i
      have := hsmall i
      omega
    have hoffu : off (embed n x u) = u :=
      embed_injOn (r := R) x (by omega) hu' hu (hoff _ h).2
    have same := recover (embed m y u)
    rw [hpr, hoffu] at same
    funext i
    exact add_right_cancel (show ctr (embed m y u) i + (u i : ZMod m) =
      y i + (u i : ZMod m) from congrFun same i)
  · intro z hz
    exact ⟨_, (hoff _ hz).1, recover z⟩

end Ising3D.Per
