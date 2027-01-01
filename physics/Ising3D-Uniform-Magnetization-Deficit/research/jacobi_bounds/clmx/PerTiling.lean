import PerCenter
import PerPatchDef

/-!
# Lifting one local change of field

Each point in the support of the lifted increment belongs to a unique
patch centered over x. Activating these copies in any order leaves the
field in each unactivated buffer equal to the base field.
-/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

/-- Sum the errors over a finite set of activation steps. -/
private theorem accumulate {α : Type} [DecidableEq α] (S : Finset α) (F : Finset α → ℝ)
    (c e : ℝ) (step : ∀ s ⊆ S, ∀ y ∈ S, y ∉ s → |F (insert y s) - F s - c| ≤ e) :
    |F S - F ∅ - S.card * c| ≤ S.card * e := by
  suffices H : ∀ s ⊆ S, |F s - F ∅ - s.card * c| ≤ s.card * e from H S (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    intro hs
    have hsub : s ⊆ S := (Finset.subset_insert _ _).trans hs
    have hstep := step s hsub y (hs (Finset.mem_insert_self _ _)) hy
    rw [Finset.card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one]
    rw [show F (insert y s) - F ∅ - (s.card + (1:ℝ)) * c =
       (F s - F ∅ - s.card*c) + (F (insert y s) - F s - c) by ring, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih hsub) hstep)

/-- Compare the field increment in one period with all copies of the
same increment on a covering cube. -/
theorem patch_lift {b : ℕ} (hb : 2 ≤ b) (hpb : PatchBound b)
    {m n r : ℕ} [NeZero m] [NeZero n] (d : n ∣ m) (hr : 0 < r)
    (hside : 2 * (b*r+1) < n) (x : T n) (g f : T n → ℝ)
    (hf : ∀ z, f z ≠ 0 → ∃ u ∈ box r, embed n x u = z) :
    |(Real.log (part (J m) ((g + f) ∘ proj d)) - Real.log (part (J m) (g ∘ proj d))) -
      ((m / n : ℕ) : ℝ)^3 * (Real.log (part (J n) (g+f)) - Real.log (part (J n) g))| ≤
      ((m / n : ℕ) : ℝ)^3 * Real.log 2 := by
  classical
  have hside' := hside.trans_le (Nat.le_of_dvd (NeZero.pos m) d)
  have br : r ≤ b*r := Nat.le_mul_of_pos_left _ (by omega)
  have hsub : box r ⊆ box (b*r) :=
    fun _ hz => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hz).trans br)
  have hinj := embed_injOn (r := b*r) x (by omega)
  obtain ⟨ctr, hctr, hcenter, recombine⟩ := patch_center d br hside x f hf
  let field (s : Finset (T m)) (z : T m) := g (proj d z) +
    if ctr z ∈ s then f (proj d z) else 0
  let F (s : Finset (T m)) := Real.log (part (J m) (field s))
  have hend : field (fiber d x) = (g + f) ∘ proj d := by
    funext z
    by_cases hz : f (proj d z) = 0
    · simp [field, hz]
    · simp [field, hctr z hz]
  have hstart : field ∅ = g ∘ proj d := by funext z; simp [field]
  have step : ∀ s ⊆ fiber d x, ∀ y ∈ fiber d x, y ∉ s →
      |F (insert y s) - F s - (Real.log (part (J n) (g+f)) - Real.log (part (J n) g))| ≤
         Real.log 2 := by
    intro s _ y hy hys
    have hπ (u : Site) : proj d (embed m y u) = embed n x u := by
      rw [proj_embed, mem_fiber.mp hy]
    let inc (z : T m) := if ctr z = y then f (proj d z) else 0
    have inc_eq : field (insert y s) = field s + inc := by
      funext z
      by_cases h : ctr z = y <;> simp [field, inc, h, hys]
    have hfield (u : ↥(box (b*r))) : field s (localMap y hside' u) = g (localMap x hside u) := by
      change field s (embed m y u.val) = g (embed n x u.val)
      by_cases hz : f (embed n x u.val) = 0
      · simp [field, hπ, hz]
      · simp [field, hπ, hcenter y hy _ u.property hz, hys]
    have hinc (u : ↥(box (b*r))) : inc (localMap y hside' u) = f (localMap x hside u) := by
      change inc (embed m y u.val) = f (embed n x u.val)
      by_cases hz : f (embed n x u.val) = 0
      · simp [inc, hπ, hz]
      · simp [inc, hπ, hcenter y hy _ u.property hz]
    have hinc_out (z : T m) (hz : z ∉ Set.range (localMap y hside')) : inc z = 0 := by
      unfold inc
      split
      · rename_i h
        by_contra hn
        obtain ⟨u, hu, he⟩ := recombine z hn
        rw [h] at he
        exact hz ⟨⟨u, hsub hu⟩, he⟩
      · rfl
    have hf_out (z : T n) (hz : z ∉ Set.range (localMap x hside)) : f z = 0 := by
      by_contra hn
      obtain ⟨u, hu, he⟩ := hf z hn
      exact hz ⟨⟨u, hsub hu⟩, he⟩
    have hfar (u : ↥(box (b*r))) (hu : r < latticeRadius (u.val - (origin (b*r)).val)) :
        inc (localMap y hside' u) = 0 := by
      rw [hinc]
      by_contra hn
      obtain ⟨v, hv, he⟩ := hf _ hn
      have heq : v = u.val := hinj (hsub hv) u.property he
      change r < latticeRadius (u.val - 0) at hu
      rw [sub_zero, ← heq] at hu
      exact hu.not_ge (mem_box_iff_latticeRadius_le.mp hv)
    unfold F
    rw [inc_eq]
    exact hpb hr le_rfl (window y hside') (window x hside) (field s) inc g f
      hfield hinc hinc_out hf_out hfar
  have h := accumulate (fiber d x) F _ _ step
  unfold F at h
  rw [hend, hstart, card_fiber, Nat.cast_pow] at h
  exact h

end Ising3D.Per
