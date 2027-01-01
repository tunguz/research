import PerGeom
import PerCover
import PerPatchDef

/-! From one patch to a complete cell. A field can be peeled off one
patch at a time, regardless of how those patches overlap. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS Filter

private theorem peel {X : Type} (L : (X → ℝ) → ℝ) (P : X → X → Prop) (B : ℝ)
    (step : ∀ x g f, (∀ z, f z ≠ 0 → P x z) → |L (g+f) - L g| ≤ B)
    (A : Finset X) (u : X → ℝ) (hc : ∀ z, u z ≠ 0 → ∃ x ∈ A, P x z) :
    |L u - L 0| ≤ A.card * B := by
  classical
  induction A using Finset.induction_on generalizing u with
  | empty =>
    have hu : u = 0 := by
      funext z
      by_contra h
      obtain ⟨x,hx,_⟩ := hc z h
      exact Finset.notMem_empty x hx
    simp [hu]
  | @insert x A hx ih =>
    let g : X → ℝ := fun z => if P x z then 0 else u z
    have hstep := step x g (u - g) (by
      intro z hz
      by_contra h
      exact hz (by simp [g,h]))
    rw [add_sub_cancel] at hstep
    have hrest := ih g (by
      intro z hz
      have hp : ¬ P x z := fun h => hz (ite_eq_left h)
      obtain ⟨y,hy,hyz⟩ := hc z (by simpa [g,hp] using hz)
      rcases Finset.mem_insert.mp hy with rfl|hin
      · contradiction
      exact ⟨y,hin,hyz⟩)
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (abs_sub_le _ (L g) _).trans (add_le_add hstep hrest)

/-- The logarithmic increment on a cell versus that on all copies.
The multiplicity factor counts cells in the larger torus. -/
def OnePatch (b : ℕ) : Prop :=
  ∀ {m n r : ℕ} [NeZero m] [NeZero n] (d : n ∣ m), 0 < r → 2 * (b*r+1) < n →
    ∀ (x : T n) (g f : T n → ℝ), (∀ z, f z ≠ 0 → ∃ u ∈ box r, embed n x u = z) →
      |(Real.log (part (J m) ((g + f) ∘ proj d)) - Real.log (part (J m) (g ∘ proj d))) -
        ((m / n : ℕ) : ℝ)^3 * (Real.log (part (J n) (g+f)) - Real.log (part (J n) g))|
      ≤ ((m / n : ℕ) : ℝ)^3 * Real.log 2

/-- Uniform over the field, even when the field depends on the side length. -/
theorem increment_bound {b : ℕ} (hb : 2 ≤ b) (step : OnePatch b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → n ∣ m →
      ∀ h : ℝ, |(pressure h m - pressure 0 m) - (pressure h n - pressure 0 n)|
        ≤ C / (n : ℝ)^3 := by
  obtain ⟨K,hK⟩ := exists_cover b hb
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((K : ℝ) + 1) * Real.log 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hK] with n hn hnK
  obtain ⟨r,hr,hside,A,hA,hcov⟩ := hnK
  intro m hm d h
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let k : ℝ := (↑(m / n : ℕ) : ℝ)
  let L (f : T n → ℝ) :=
    Real.log (part (J m) (f ∘ proj d)) - k^3 * Real.log (part (J n) f)
  let P (x z : T n) := ∃ u ∈ box r, embed n x u = z
  have hp := peel L P (k^3 * Real.log 2) (by
    intro x g f hf
    convert step d hr hside x g f hf using 2
    unfold L k
    ring) A (fun _ => h) (fun z _ => hcov z)
  change |(lp m h - k^3 * lp n h) - (lp m 0 - k^3 * lp n 0)| ≤ _ at hp
  have hkm : k * n = (m : ℝ) := by
    unfold k
    rw [← Nat.cast_mul, Nat.div_mul_cancel d]
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hk : 0 < k := pos_of_mul_pos_left (hkm.symm ▸ hm' : (0:ℝ) < k * n) hn'.le
  simp only [pressure, dite_eq_right hm.ne', dite_eq_right hn.ne', pres]
  rw [show (m : ℝ)^3 = k^3 * (n : ℝ)^3 by rw [← mul_pow, hkm],
    show lp m h / (k^3 * (n : ℝ)^3) - lp m 0 / (k^3 * (n : ℝ)^3) -
      (lp n h / (n : ℝ)^3 - lp n 0 / (n : ℝ)^3) =
      ((lp m h - k^3 * lp n h) - (lp m 0 - k^3 * lp n 0)) / (k^3 * (n : ℝ)^3) by
        field_simp
        ring,
    abs_div, abs_of_pos (show 0 < k^3 * (n : ℝ)^3 by positivity)]
  apply (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ k^3 * (n : ℝ)^3)).trans
  rw [show (A.card:ℝ) * (k^3 * Real.log 2) / (k^3 * (n : ℝ)^3) =
      (A.card : ℝ) * Real.log 2 / (n : ℝ)^3 by field_simp]
  gcongr
  exact (Nat.cast_le.mpr hA).trans (le_add_of_nonneg_right zero_le_one)

end Ising3D.Per
