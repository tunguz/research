module
import Full

/-! Check the mathematical statement through a new import of the compiled proof. -/

open Doro

example : ∀ (L : Type) [MoufangLoop L] [Finite L],
    nucleus L = {1} → commutant L = {1} :=
  Doro.Imported.finiteDoro_of_full_cfsg

#print axioms Doro.Imported.finiteDoro_of_full_cfsg
