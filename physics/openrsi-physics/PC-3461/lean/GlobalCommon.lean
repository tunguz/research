import GlobalResult

/- The overlap defined solely from the given homeomorphism. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Global
open AdSGeometry

variable {n m : ℕ} [NeZero m] [NeZero n] {a b : Space}

def common (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (φ : Spacetime q → Spacetime w) :=
  {x ∈ band | φ (projection a q x) ∈ projection b w '' band}

theorem common_sub (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (φ : Spacetime q → Spacetime w) : common a b q w φ ⊆ band := fun _ hx => hx.1

theorem common_open {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} (ha : Twisted a) (hb : Twisted b)
    (φ : Spacetime q ≃ₜ Spacetime w) : IsOpen (common a b q w φ) := by
  have c := φ.continuous.comp_continuousOn (localChart ha q).continuousOn
  exact c.isOpen_inter_preimage band_open (ambient hb w).isOpen

#print axioms common_open
end PC3461.Global
end
