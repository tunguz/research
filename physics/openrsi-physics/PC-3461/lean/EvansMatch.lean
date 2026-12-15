import EvansSigns
import EvansIndices
import EvansConstraints

/- The physical matching step uses every component of the radial jet.
We only discard five entries temporarily to take a square determinant. -/
open Set Matrix
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans
open Junction

abbrev Plane := Matrix (Fin 20) (Fin 5) ℝ
abbrev Amplitude := Fin 5 → ℝ
abbrev Jet := Fin 20 → ℝ

def Xcol (j : Fin 5) : Ix := Fin.castAdd 5 (Fin.castAdd 5 j)
def Ycol (j : Fin 5) : Ix := Fin.castAdd 5 (Fin.natAdd 5 j)
def Gcol (j : Fin 5) : Ix := Fin.natAdd 10 j

def matching (σ : ℝ) (X Y : Plane) : Mat := Matrix.of fun i =>
  Fin.append (Fin.append (X (retain i)) (Y (retain i))) (gauge (w σ) (retain i))

/-- Two endpoint enclosures of the actual radial data will be needed. The
gauge columns are handled separately by exact arithmetic. -/
def EndBox (a : MatZ) (X Y : Plane) : Prop :=
  (∀ i j, |10^40 * X (retain i) j - (a i (Xcol j) : ℝ)| ≤ 2) ∧
  (∀ i j, |10^40 * Y (retain i) j - (a i (Ycol j) : ℝ)| ≤ 2)

theorem complete_box {σ : ℝ} {a : MatZ} {X Y : Plane} (he : EndBox a X Y)
    (hg : ∀ i j, |10^40 * gauge (w σ) (retain i) j - (a i (Gcol j) : ℝ)| ≤ 2) :
    InBox a (matching σ X Y) := by
  intro i j
  induction j using Fin.addCases (m := 10) (n := 5) with
  | left j =>
    induction j using Fin.addCases (m := 5) (n := 5) with
    | left j => simpa only [matching, of_apply, Fin.append_left, Xcol] using he.1 i j
    | right j => simpa only [matching, of_apply, Fin.append_left, Fin.append_right,
        Ycol] using he.2 i j
  | right j => simpa only [matching, of_apply, Fin.append_right, Gcol] using hg i j

theorem matching_continuous {X Y : ℝ → Plane} {s : Set ℝ}
    (hx : ContinuousOn X s) (hy : ContinuousOn Y s) :
    ContinuousOn (fun r => matching r (X r) (Y r)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  refine continuous_matrix fun i j => ?_
  simp only [Set.domRestrict_apply, matching, of_apply]
  induction j using Fin.addCases (m := 10) (n := 5) with
  | left j =>
    simp only [Fin.append_left]
    induction j using Fin.addCases (m := 5) (n := 5) with
    | left j =>
      simp only [Fin.append_left]
      exact hx.matrix_elem _ _
    | right j =>
      simp only [Fin.append_right]
      exact hy.matrix_elem _ _
  | right j =>
    simp only [Fin.append_right]
    exact (gauge_continuous _ _).comp (continuous_subtype_val.div_const _)

theorem recover_jet (u : ℝ) {v : Jet} (h : fullConstraints u *ᵥ v = 0)
    (hr : ∀ i, v (retain i) = 0) : v = 0 := by
  have hq (i : Fin 10) : v (Fin.castAdd 10 i) = 0 := by
    simpa only [retain, Fin.append_left] using hr (Fin.castAdd 5 i)
  have hk (i : Fin 5) : v (Fin.natAdd 10 (keep i)) = 0 := by
    simpa only [retain, Fin.append_right] using hr (Fin.natAdd 10 i)
  have hd := recover u _ (constraints_of_Q_zero u h hq) hk
  funext i
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => exact hq i
  | right i => exact congrFun hd i

theorem split_matching (σ : ℝ) (X Y : Plane) (v : Ix → ℝ) (i : Ix) :
    (matching σ X Y *ᵥ v) i =
    (X *ᵥ (v ∘ Xcol) + Y *ᵥ (v ∘ Ycol) + gauge (w σ) *ᵥ (v ∘ Gcol)) (retain i) := by
  simp only [mulVec, dotProduct, Pi.add_apply]
  rw [Fin.sum_univ_add (a := 10) (b := 5), Fin.sum_univ_add (a := 5) (b := 5)]
  simp only [matching, of_apply, Fin.append_left, Fin.append_right, Xcol, Ycol,
    Gcol, Function.comp_apply]

private theorem zero_split {v : Ix → ℝ} (hx : v ∘ Xcol = 0)
    (hy : v ∘ Ycol = 0) (hg : v ∘ Gcol = 0) : v = 0 := by
  funext i
  induction i using Fin.addCases (m := 10) (n := 5) with
  | left i =>
    induction i using Fin.addCases (m := 5) (n := 5) with
    | left i => exact congrFun hx i
    | right i => exact congrFun hy i
  | right i => exact congrFun hg i

/-- A nonzero leading amplitude cannot evolve into a gauge displacement. -/
def Physical (u : ℝ) (X : Plane) : Prop :=
  ∀ a g : Amplitude, X *ᵥ a + gauge u *ᵥ g = 0 → a = 0

/-- A common nonzero class in the quotient of the full constrained jet
space by the five-dimensional subspace of radial-gauge displacements. -/
def Matched (u : ℝ) (X Y : Plane) : Prop :=
  ∃ a b g : Amplitude, a ≠ 0 ∧ b ≠ 0 ∧
    X *ᵥ a + Y *ᵥ b + gauge u *ᵥ g = 0 ∧
    (∀ h, X *ᵥ a ≠ gauge u *ᵥ h) ∧ (∀ h, Y *ᵥ b ≠ gauge u *ᵥ h)

private theorem not_gauge {u : ℝ} {X : Plane} (hp : Physical u X)
    {a : Amplitude} (ha : a ≠ 0) (g : Amplitude) : X *ᵥ a ≠ gauge u *ᵥ g := by
  intro he
  apply ha
  apply hp a (-g)
  rw [he, mulVec_neg, add_neg_cancel]

theorem matched_of_kernel {σ : ℝ} {X Y : Plane}
    (cx : fullConstraints (w σ) * X = 0) (cy : fullConstraints (w σ) * Y = 0)
    (px : Physical (w σ) X) (py : Physical (w σ) Y)
    {v : Ix → ℝ} (hn : v ≠ 0) (hz : matching σ X Y *ᵥ v = 0) :
    Matched (w σ) X Y := by
  let a := v ∘ Xcol
  let b := v ∘ Ycol
  let g := v ∘ Gcol
  have he : X *ᵥ a + Y *ᵥ b + gauge (w σ) *ᵥ g = 0 := by
    apply recover_jet (w σ)
    · simp only [mulVec_add, mulVec_mulVec, cx, cy, fullConstraints_gauge, zero_mulVec, add_zero]
    · intro i
      rw [← split_matching, hz]
      rfl
  have hpair (ha : a = 0) (hb : b = 0) : False := by
    rw [ha, hb, mulVec_zero, mulVec_zero, zero_add, zero_add] at he
    have hg := gauge_injective (w σ) (he.trans (mulVec_zero _).symm)
    exact hn (zero_split ha hb hg)
  have ha : a ≠ 0 := by
    intro h
    apply hpair h
    apply py b g
    simpa only [h,mulVec_zero,zero_add] using he
  have hb : b ≠ 0 := by
    intro h
    apply ha
    apply px a g
    simpa only [h,mulVec_zero,add_zero] using he
  exact ⟨a,b,g,ha,hb,he,not_gauge px ha,not_gauge py hb⟩

#print axioms complete_box
#print axioms matching_continuous
#print axioms recover_jet
#print axioms split_matching
#print axioms matched_of_kernel
end PC3461.Evans
