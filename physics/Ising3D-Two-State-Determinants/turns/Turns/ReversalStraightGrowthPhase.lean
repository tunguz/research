import Turns.ReversalStraightGrowthRows
import Turns.ReversalStraightWave
import Turns.ReversalStraightActive

/-!
# Independent wave and signed-axis variables at the upper face

We retain both the positive and negative active phase exponents. The wave
labels in the physical Laurent ring begin at zero on the first inactive
axis. The active Laurent ring tracks all three labels without renumbering.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries LaurentNorm Boundary ProjectionMoments
variable {K A : Type*} [CommRing K] [CommRing A]

def phaseC (A : Type*) [CommRing A] : Phases A →+* Series (Phases A) :=
  (constantPhase (Phases A)).comp C

def liftC (A : Type*) [CommRing A] : A →+* Phases A :=
  AddMonoidAlgebra.singleZeroRingHom

theorem liftC_eq (a : A) : liftC A a = ProjectionMoments.const a := rfl

def waveVar (r : A) (m : ℕ) (j : Fin 3) : Series (Phases A) :=
  if j.val < m then 1 else wave (liftC A r) ⟨j.val - m, by omega⟩

def plusVar (A : Type*) [CommRing A] (m : ℕ) (j : Fin 3) : Series (Phases A) :=
  if j.val < m then phaseC A (ProjectionMoments.V j) else 1

def minusVar (A : Type*) [CommRing A] (m : ℕ) (j : Fin 3) : Series (Phases A) :=
  if j.val < m then phaseC A (ProjectionMoments.W j) else 1

def phaseVars (p E c r : A) (m : ℕ) : Fin 16 → Series (Phases A) :=
  ![shift (liftC A p), shift (liftC A E), shift (liftC A c), 0, 0, shift (liftC A (r^2)), 1,
    waveVar r m 0, waveVar r m 1, waveVar r m 2, plusVar A m 0, plusVar A m 1, plusVar A m 2,
    minusVar A m 0, minusVar A m 1, minusVar A m 2]

def phaseHom (φ : K →+* A) (p E c r : A) (m : ℕ) :
    MvPolynomial (Fin 16) K →+* Series (Phases A) :=
  MvPolynomial.eval₂Hom ((phaseC A).comp ((liftC A).comp φ)) (phaseVars p E c r m)

theorem phaseHom_X (φ : K →+* A) (p E c r : A) (m : ℕ) (j : Fin 16) :
    phaseHom φ p E c r m (MvPolynomial.X j) = phaseVars p E c r m j := by
  rw [phaseHom,MvPolynomial.eval₂Hom_X']

theorem phaseHom_C (φ : K →+* A) (p E c r : A) (m : ℕ) (a : K) :
    phaseHom φ p E c r m (MvPolynomial.C a) = phaseC A (liftC A (φ a)) := by
  rw [phaseHom,MvPolynomial.eval₂Hom_C]
  rfl

end Turns.Reversal.Straight.Infinity.Jet
