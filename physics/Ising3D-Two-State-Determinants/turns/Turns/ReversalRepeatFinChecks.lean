import Turns.ReversalRepeatFinDecode
import Turns.ReversalRepeatFinCheckZero
import Turns.ReversalRepeatFinCheckPlus
import Turns.ReversalRepeatFinCheckMinus

/-!
# Secondary elimination

Only degrees up to 22 are needed on the two signed charts. In the zero
chart two extra cube roots at 24 and 30 suffice. Comparing the left sides
to the sparse rows is separate from checking each product.
-/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem sameE : agree eqsE (rows 0) = true := by decide +kernel
private theorem sameD : agree eqsD (rows 0) = true := by decide +kernel
private theorem sameG : agree eqsG (rows 0) = true := by decide +kernel
private theorem samePlus : agree eqsPlus (rows 1) = true := by decide +kernel
private theorem sameMinus : agree eqsMinus (rows (-1)) = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem checked {R : ℕ → Poly}
    (ht : ∀ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) →
      (rows q).map Finite.polynomial = (orders q).map (generator R q)) :
    Checks R := by
  have hz := ht 0 (.inl rfl)
  have hp := ht 1 (.inr (.inl rfl))
  have hm := ht (-1) (.inr (.inr rfl))
  refine ⟨⟨15,?_⟩,⟨14,?_⟩,⟨11,?_⟩,⟨11,?_⟩,⟨6,?_⟩⟩
  · rw [← targetPlus_value]
    exact solved hp targetPlus samePlus productPlus
  · rw [← targetMinus_value]
    exact solved hm targetMinus sameMinus productMinus
  · rw [← targetG_value]
    exact solved hz targetG sameG productG
  · rw [← targetD_value]
    exact solved hz targetD sameD productD
  · rw [← targetE_value]
    exact solved hz targetE sameE productE

end Turns.Reversal.Poles.Secondary
