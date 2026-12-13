import DoroPilot.FiniteDoroCFSG
import DoroIntegration.D4Pin
import DoroIntegration.D4Outer
import DoroIntegration.D4Lang

/-! # Split D₄ automorphism data in the hyperbolic model

The same comparison intertwines the field and graph sections, gives the
torus lifts, and identifies the inner-diagonal group for Lang descent.
-/

namespace Doro.Imported

theorem splitD4Lang : SplitD4Lang := by
  intro F _ _ _
  obtain ⟨e,hx,hy⟩ := pinned_equiv F
  have h : Split.Pins e := ⟨hx,hy⟩
  obtain ⟨L,hL⟩ := fieldSection_exists e hx hy
  refine ⟨L.range, Split.outer h L hL, Split.torus h L hL, ?_⟩
  exact langData_of_pins _ e hx hy (Split.inndiag_iff h L hL)

theorem splitD4Structure : SplitD4Structure :=
  splitD4Structure_of_lang splitD4Lang

theorem splitD4Tables : D4AutomorphismTables :=
  d4AutomorphismTables_of_structure splitD4Structure

end Doro.Imported
