import DoroPilot.InvolutionFusion
import CFSG.LocalAnalysis.ZStar

/-! The isolated-involution theorem, imported with its proof. -/

namespace Doro.Imported

theorem zStar : GlaubermanZStar :=
  glaubermanZStar_of_isolated CFSG.ZStar.glauberman_zStar

end Doro.Imported
