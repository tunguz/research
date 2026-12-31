import Turns.PressureOrbitEdges

/-!
# Orbit labels and the bond order for the two quotient cubes

The representative of a vertex orbit is the least base-six coordinate code
among its rotations. The remainder of its label modulo fifteen gives the slot
in the packed boundary state. Slots are reused after the last incident edge.
-/

namespace Turns.Pressure.Degree30

open Ising3D

private def siteIndex (v : Site) : ℕ :=
  36 * (v 0).toNat + 6 * (v 1).toNat + (v 2).toNat

private def orbitIndex (v : Site) : ℕ :=
  min (siteIndex v) (min (siteIndex (cycSite v)) (siteIndex (cycSite (cycSite v))))

/-- Greedy slot allocation in order of first incidence, using the first
free slot. The table is indexed by the representative's base-six code. -/
private def slots (m : ℕ) : List ℕ :=
  match m with
  | 5 =>
    [0, 1, 2, 0, 1, 0, 0, 0, 4, 6, 8, 0, 0, 1, 7, 9, 10, 0, 0, 2, 1, 8, 0, 0,
     0, 0, 7, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 3, 2, 0,
     0, 0, 4, 5, 1, 0, 0, 0, 6, 3, 5, 0, 0, 0, 4, 6, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 7, 0, 0, 0, 0, 8, 1, 0,
     0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 =>
    [0, 1, 2, 0, 1, 2, 0, 0, 4, 6, 8, 11, 0, 1, 7, 10, 13, 10, 0, 2, 9, 14, 12, 9,
     0, 0, 2, 11, 10, 0, 0, 1, 9, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 3, 5, 3, 5, 0,
     0, 0, 4, 6, 3, 2, 0, 0, 7, 4, 5, 1, 0, 0, 8, 6, 3, 5, 0, 0, 7, 4, 6, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1, 13, 8, 0, 0, 0, 14, 11, 9,
     0, 0, 0, 12, 10, 1, 0, 0, 0, 13, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 6, 1,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | _ => []

/-- The quotient and remainder modulo fifteen encode the orbit and slot. -/
def orbitLabel (m : ℕ) (v : Site) : ℕ :=
  let i := orbitIndex v
  15 * (i + 1) + (slots m).getD i 0 % 15

/-- Sources of positive first-direction bonds, ordered by coordinate sum
and lexicographically within each level. -/
def sweepEdges (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  match m with
  | 5 =>
    [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 2), (0, 1, 1),
     (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0), (0, 0, 3), (0, 1, 2),
     (0, 2, 1), (0, 3, 0), (1, 0, 2), (1, 1, 1), (1, 2, 0), (2, 0, 1),
     (2, 1, 0), (3, 0, 0), (0, 0, 4), (0, 1, 3), (0, 2, 2), (0, 3, 1),
     (0, 4, 0), (1, 0, 3), (1, 1, 2), (1, 2, 1), (1, 3, 0), (2, 0, 2),
     (2, 1, 1), (2, 2, 0), (3, 0, 1), (3, 1, 0), (0, 1, 4), (0, 2, 3),
     (0, 3, 2), (0, 4, 1), (1, 0, 4), (1, 1, 3), (1, 2, 2), (1, 3, 1),
     (1, 4, 0), (2, 0, 3), (2, 1, 2), (2, 2, 1), (2, 3, 0), (3, 0, 2),
     (3, 1, 1), (3, 2, 0), (0, 2, 4), (0, 3, 3), (0, 4, 2), (1, 1, 4),
     (1, 2, 3), (1, 3, 2), (1, 4, 1), (2, 0, 4), (2, 1, 3), (2, 2, 2),
     (2, 3, 1), (2, 4, 0), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0),
     (0, 3, 4), (0, 4, 3), (1, 2, 4), (1, 3, 3), (1, 4, 2), (2, 1, 4),
     (2, 2, 3), (2, 3, 2), (2, 4, 1), (3, 0, 4), (3, 1, 3), (3, 2, 2),
     (3, 3, 1), (3, 4, 0), (0, 4, 4), (1, 3, 4), (1, 4, 3), (2, 2, 4),
     (2, 3, 3), (2, 4, 2), (3, 1, 4), (3, 2, 3), (3, 3, 2), (3, 4, 1),
     (1, 4, 4), (2, 3, 4), (2, 4, 3), (3, 2, 4), (3, 3, 3), (3, 4, 2),
     (2, 4, 4), (3, 3, 4), (3, 4, 3), (3, 4, 4)]
  | 6 =>
    [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 2), (0, 1, 1),
     (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0), (0, 0, 3), (0, 1, 2),
     (0, 2, 1), (0, 3, 0), (1, 0, 2), (1, 1, 1), (1, 2, 0), (2, 0, 1),
     (2, 1, 0), (3, 0, 0), (0, 0, 4), (0, 1, 3), (0, 2, 2), (0, 3, 1),
     (0, 4, 0), (1, 0, 3), (1, 1, 2), (1, 2, 1), (1, 3, 0), (2, 0, 2),
     (2, 1, 1), (2, 2, 0), (3, 0, 1), (3, 1, 0), (4, 0, 0), (0, 0, 5),
     (0, 1, 4), (0, 2, 3), (0, 3, 2), (0, 4, 1), (0, 5, 0), (1, 0, 4),
     (1, 1, 3), (1, 2, 2), (1, 3, 1), (1, 4, 0), (2, 0, 3), (2, 1, 2),
     (2, 2, 1), (2, 3, 0), (3, 0, 2), (3, 1, 1), (3, 2, 0), (4, 0, 1),
     (4, 1, 0), (0, 1, 5), (0, 2, 4), (0, 3, 3), (0, 4, 2), (0, 5, 1),
     (1, 0, 5), (1, 1, 4), (1, 2, 3), (1, 3, 2), (1, 4, 1), (1, 5, 0),
     (2, 0, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1), (2, 4, 0), (3, 0, 3),
     (3, 1, 2), (3, 2, 1), (3, 3, 0), (4, 0, 2), (4, 1, 1), (4, 2, 0),
     (0, 2, 5), (0, 3, 4), (0, 4, 3), (0, 5, 2), (1, 1, 5), (1, 2, 4),
     (1, 3, 3), (1, 4, 2), (1, 5, 1), (2, 0, 5), (2, 1, 4), (2, 2, 3),
     (2, 3, 2), (2, 4, 1), (2, 5, 0), (3, 0, 4), (3, 1, 3), (3, 2, 2),
     (3, 3, 1), (3, 4, 0), (4, 0, 3), (4, 1, 2), (4, 2, 1), (4, 3, 0),
     (0, 3, 5), (0, 4, 4), (0, 5, 3), (1, 2, 5), (1, 3, 4), (1, 4, 3),
     (1, 5, 2), (2, 1, 5), (2, 2, 4), (2, 3, 3), (2, 4, 2), (2, 5, 1),
     (3, 0, 5), (3, 1, 4), (3, 2, 3), (3, 3, 2), (3, 4, 1), (3, 5, 0),
     (4, 0, 4), (4, 1, 3), (4, 2, 2), (4, 3, 1), (4, 4, 0), (0, 4, 5),
     (0, 5, 4), (1, 3, 5), (1, 4, 4), (1, 5, 3), (2, 2, 5), (2, 3, 4),
     (2, 4, 3), (2, 5, 2), (3, 1, 5), (3, 2, 4), (3, 3, 3), (3, 4, 2),
     (3, 5, 1), (4, 0, 5), (4, 1, 4), (4, 2, 3), (4, 3, 2), (4, 4, 1),
     (4, 5, 0), (0, 5, 5), (1, 4, 5), (1, 5, 4), (2, 3, 5), (2, 4, 4),
     (2, 5, 3), (3, 2, 5), (3, 3, 4), (3, 4, 3), (3, 5, 2), (4, 1, 5),
     (4, 2, 4), (4, 3, 3), (4, 4, 2), (4, 5, 1), (1, 5, 5), (2, 4, 5),
     (2, 5, 4), (3, 3, 5), (3, 4, 4), (3, 5, 3), (4, 2, 5), (4, 3, 4),
     (4, 4, 3), (4, 5, 2), (2, 5, 5), (3, 4, 5), (3, 5, 4), (4, 3, 5),
     (4, 4, 4), (4, 5, 3), (3, 5, 5), (4, 4, 5), (4, 5, 4), (4, 5, 5)]
  | _ => []

theorem orbitLabel_ge (m : ℕ) (v : Site) : 15 ≤ orbitLabel m v := by
  unfold orbitLabel
  dsimp only
  omega

theorem orbitLabel_rot (m : ℕ) (v : Site) : orbitLabel m (cycSite v) = orbitLabel m v := by
  have h : orbitIndex (cycSite v) = orbitIndex v := by
    simp only [orbitIndex, cycSite_three]
    omega
  simp only [orbitLabel, h]

private theorem orbitIndex_mem (v : Site) :
    orbitIndex v = siteIndex v ∨ orbitIndex v = siteIndex (cycSite v) ∨
      orbitIndex v = siteIndex (cycSite (cycSite v)) := by
  unfold orbitIndex
  omega

private theorem siteIndex_inj {m : ℕ} (hm : m ≤ 6) {x y : Site}
    (hx : x ∈ box (fun _ ↦ m)) (hy : y ∈ box (fun _ ↦ m))
    (h : siteIndex x = siteIndex y) : x = y := by
  have hx0 := mem_box.mp hx 0
  have hx1 := mem_box.mp hx 1
  have hx2 := mem_box.mp hx 2
  have hy0 := mem_box.mp hy 0
  have hy1 := mem_box.mp hy 1
  have hy2 := mem_box.mp hy 2
  unfold siteIndex at h
  have e₀ : x 0 = y 0 := by omega
  have e₁ : x 1 = y 1 := by omega
  have e₂ : x 2 = y 2 := by omega
  funext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

/-- Only cyclic permutations of the coordinates can have equal labels.
The proof uses the quotient by fifteen, independently of the slot allocation. -/
theorem orbitLabel_inj (m : ℕ) (hm : m = 5 ∨ m = 6) (x y : Site)
    (hx : x ∈ box (fun _ ↦ m)) (hy : y ∈ box (fun _ ↦ m))
    (h : orbitLabel m x = orbitLabel m y) :
    x = y ∨ x = cycSite y ∨ x = cycSite (cycSite y) := by
  have he : orbitIndex x = orbitIndex y := by
    simp only [orbitLabel] at h
    omega
  have rot {v : Site} (hv : v ∈ box (fun _ ↦ m)) : cycSite v ∈ box (fun _ ↦ m) :=
    mem_box.mpr fun d ↦ mem_box.mp hv (d + 2)
  have hm' : m ≤ 6 := by omega
  let S := fun v : Site ↦ v = y ∨ v = cycSite y ∨ v = cycSite (cycSite y)
  have back {v : Site} (hv : S (cycSite v)) : S v := by
    rcases hv with e | e | e
    · exact Or.inr (Or.inr (by rw [← e, cycSite_three]))
    · exact Or.inl (cycSite_injective e)
    · exact Or.inr (Or.inl (cycSite_injective e))
  have same {v : Site} (hv : v ∈ box (fun _ ↦ m)) (e : orbitIndex x = siteIndex v) :
      S v := by
    rw [e] at he
    rcases orbitIndex_mem y with f | f | f
    · exact Or.inl (siteIndex_inj hm' hv hy (he.trans f))
    · exact Or.inr (Or.inl (siteIndex_inj hm' hv (rot hy) (he.trans f)))
    · exact Or.inr (Or.inr (siteIndex_inj hm' hv (rot (rot hy)) (he.trans f)))
  rcases orbitIndex_mem x with e | e | e
  · exact same hx e
  · exact back (same (rot hx) e)
  · exact back (back (same (rot (rot hx)) e))

open Finset


theorem sweepEdges_eq (m : ℕ) (hm : m = 5 ∨ m = 6) :
    (sweepEdges m).toFinset.image srcBond = R m := by
  have h : (sweepEdges m).toFinset = range (m - 1) ×ˢ range m ×ˢ range m := by
    rcases hm with rfl | rfl <;> decide +kernel
  rw [h, range_image_srcBond]

end Turns.Pressure.Degree30
