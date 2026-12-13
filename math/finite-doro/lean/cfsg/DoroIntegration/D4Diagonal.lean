import DoroPilot.D4FieldPins
import DoroPilot.D4Cartan

/-! # Diagonal action on the signed simple root groups -/

namespace Doro.D4

variable {F : Type*} [Field F] {a : MulAut (Projective F)}

/-- A split torus element acts by reciprocal scalars on opposite root groups. -/
def PairedToral (a : MulAut (Projective F)) : Prop :=
  ∃ d : Node → Fˣ, ∀ n (o : Bool) u,
    a (projectivePin n o u) = projectivePin n o ((if o then (d n)⁻¹ else d n : Fˣ).val * u)

theorem PairedToral.toral (ha : PairedToral a) : ToralAction a := by
  obtain ⟨d,hd⟩ := ha
  exact fun n o => ⟨_, hd n o⟩

end Doro.D4
