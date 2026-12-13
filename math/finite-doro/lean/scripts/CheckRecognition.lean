import DoroPilot

/-! Regression checks for the public recognition statements and small fields. -/

open Doro

variable {ι : Type*} {G : ι → Type} [∀ i, Group (G i)]

example : ClassificationStatement G → SimpleFamilyData G → SplitD4Structure →
    GlaubermanZStar → SimpleEvenOrder → LiebeckRecognition := liebeckRecognition_of_cfsg

example : ClassificationStatement G → SimpleFamilyData G → SplitD4Structure →
    GlaubermanZStar → SimpleEvenOrder → HallLiebeckRecognition := hallLiebeckRecognition_of_cfsg

example : ClassificationStatement G → SimpleFamilyData G → SplitD4Structure →
    GlaubermanZStar → SimpleEvenOrder → Q0 := q0_of_cfsg

example : ClassificationStatement G → SimpleFamilyData G → SplitD4Structure →
    GlaubermanZStar → SimpleEvenOrder → ∀ (L : Type) [MoufangLoop L] [Finite L],
      nucleus L = {1} → commutant L = {1} := finiteDoro_of_cfsg

example (h : ClassificationStatement G) (a : SimpleFamilyData G) (d : SplitD4Lang)
    (f : SimpleInvolutionFusion) : FiniteDoro :=
  finiteDoro_of_liebeckRecognition (liebeckRecognition_of_cfsg_fusion h a
    (splitD4Structure_of_lang d) f)

example (F : Type*) [Field F] [Finite F] : D4.AtMostTwoClasses (D4.graphReflection F) :=
  D4.graph_classes F

example : D4.AtMostTwoClasses (D4.graphReflection (ZMod 2)) := D4.graph_classes _
example : D4.AtMostTwoClasses (D4.graphReflection (ZMod 3)) := D4.graph_classes _

example (F : Type*) [Field F] : D4.WittExtension F := D4.wittExtension F
example (F : Type*) [Field F] : D4.OrthogonalGeneration F := D4.orthogonalGeneration F
example (F : Type*) [Field F] : D4.WallSpinor F := D4.wallSpinor F
