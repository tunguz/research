import GlobalSmooth

/- Global nonhomogeneous classification expressed in the actual quotient
coordinates, with an explicit metric tensor from each scalar solution. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global

variable {a b : Space} {n m : ℕ} [NeZero n] [NeZero m]

/-- The representatives condition is chart independent. In particular
it requires neither existence of local lifts nor preservation of the
axes, of the leaf decomposition, or of either angular direction. -/
theorem quotientClassification (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) (vary : Varying a) :
    (∃ φ : Spacetime q ≃ₜ Spacetime w, Preserves a b q w φ) ↔
      m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  rw [← classification q w fa fb ha hb vary]
  exact ⟨fun ⟨φ,h⟩ => ⟨φ,h.overlap fa fb ha hb⟩,fun ⟨φ,h⟩ => ⟨φ,h.preserves fb hb⟩⟩

/-- Starting from the scalar equations, construct both normalized
spacetime metrics and classify the nonhomogeneous case for every
choice of finite free angular quotients. -/
theorem fromModels {G P Q H R S : ℝ → ℝ} {K B : ℝ}
    (h : Model K G P Q) (r : Model B H R S) (hk : 0 < K) (hb : 0 < B)
    (vary : ¬ ∃ m, ∀ x ∈ I, G x = m) :
    ∃ om on' : ℝ → ℝ, om 0 = 0 ∧ on' 0 = 0 ∧
    let a := modelSpace h om
    let b := modelSpace r on'
    Full a ∧ Full b ∧ Twisted a ∧ Twisted b ∧
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (q : (ZMod m)ˣ) (w : (ZMod n)ˣ),
      ((∃ φ : Spacetime q ≃ₜ Spacetime w, Preserves a b q w φ) ↔
        m = n ∧ K = B ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u G P Q H R S ∧
          HEq w (if swap u then q⁻¹ else q)) := by
  obtain ⟨om,zo,fa,ta⟩ := realize h hk
  obtain ⟨on',zp,fb,tb⟩ := realize r hb
  exact ⟨om,on',zo,zp,fa,fb,ta,tb,
    fun _ _ _ _ q w => quotientClassification q w fa fb ta tb vary⟩

#print axioms quotientClassification
#print axioms fromModels
end PC3461.Global
end
