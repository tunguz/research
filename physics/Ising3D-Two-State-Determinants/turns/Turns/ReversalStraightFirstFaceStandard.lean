import Turns.ReversalStraightFirstFaceLinear
import Turns.ReversalProjectionMap

/-!
# Three-variable filtration in the straight chart

Here t marks p,E,q, and the scalar ℓ is ℓ′−2qt. The variables B and
ℓ′ have degree zero in this filtration. The Y series is still taken
first, so no substitution in an infinite logarithm is required.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face.Std
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
open Joint (φ φ_const φ_V φ_W aux scalar_nice aux_nice)

variable {R : Type*} [CommRing R] (p E ℓ' B q : R)

def data : Input (TSeries R) :=
  ⟨aux R,1,Joint.scalar R B,X * aux R,Joint.scalar R ℓ' - Joint.scalar R (2*q)*C X,
    Joint.scalar R p,Joint.scalar R q,Joint.scalar R E⟩

def determinant : TSeries R :=
  Input.Formula.value (data p E ℓ' B q) (φ R) X (C X)

local notation "D" => data p E ℓ' B q

theorem F_nice (i : Fin 3) : Nice (Input.Formula.F D (φ R) X (C X) i) := by
  rw [Input.Formula.F,map_add,map_mul,φ_const,φ_const,map_sub,map_mul,φ_const,φ_const,
    sub_mul,mul_assoc]
  exact ((Joint.L_nice p E ℓ' B q i).add (Nice.Y.mul
    (((scalar_nice B).mul (Joint.w_nice p E ℓ' B q i)).add
      ((scalar_nice ℓ').sub ((scalar_nice (2*q)).mul Nice.t))))).add
    (Nice.Y.mul (((((scalar_nice p).add (scalar_nice q)).add ((Nice.Y.mul aux_nice).mul
    (scalar_nice E))).mul (Joint.S_nice p E ℓ' B q i)).sub (((Nice.two.mul (scalar_nice p)).add
    (Nice.two.mul (scalar_nice q))).mul Nice.t)))

theorem nice : Nice (determinant p E ℓ' B q) := by
  have h := Joint.H_nice p E ℓ' B q
  have f := F_nice p E ℓ' B q
  have d (i j k : Fin 3) : Nice (Input.Formula.delta D (φ R) X (C X) i j k) :=
    ((((h i).sub (f i)).mul (f j)).mul (f k)).sub
      ((Joint.cross_nice p E ℓ' B q i j).mul (f k))
  exact (((((f 0).mul (f 1)).mul (f 2)).add (d 0 1 2)).add (d 1 2 0)).add (d 2 0 1)

theorem constant : constantCoeff (determinant p E ℓ' B q) = 1 := by
  simp [determinant,Input.Formula.value,Input.Formula.delta,Input.Formula.H,Input.Formula.F,
    Input.Formula.L,Input.Formula.pairTerm]

theorem determinant_joint :
    determinant p E 0 0 q = Joint.determinant p E 0 0 q := by
  have h : data p E 0 0 q = Joint.data p E 0 0 q := by
    simp only [data,Joint.data,map_zero,zero_mul,zero_sub,map_neg,neg_mul]
  rw [determinant,h]; rfl

variable [Algebra ℚ R]

def logRow (n : ℕ) : PS R :=
  coeff n (transpose _ (logOf (determinant p E ℓ' B q)))

def row (m r n : ℕ) : R⟦X⟧ := output m r (logRow p E ℓ' B q n)

theorem row_coeff (m r n j : ℕ) :
    coeff j (row p E ℓ' B q m r n) =
      test R m r (coeff n (coeff j (logOf (determinant p E ℓ' B q)))) := by
  rw [row,output,coeff_mk,logRow,coeff_transpose]

theorem lower (m r n : ℕ) (hn : n < m) (hm : m ≤ 3) :
    row p E ℓ' B q m r n = 0 := by
  ext1 j
  rw [row_coeff,map_zero]
  change coeff r (active (omegaSeries R) (xi R) _ m) = 0
  rw [active_vanish _ _ (fun i hi => by simp [xi_eq,not_lt_of_ge hi])
    ((nice p E ℓ' B q).good.log (constant _ _ _ _ _) j n) hn hm,map_zero]

def total (r n : ℕ) : R⟦X⟧ :=
  row p E ℓ' B q 1 r n + 2 * row p E ℓ' B q 2 r n +
    algebraMap ℚ _ (4/3) * row p E ℓ' B q 3 r n

theorem total_zero (r : ℕ) : total p E ℓ' B q r 0 = 0 := by
  rw [total,lower _ _ _ _ _ 1 r 0 (by decide) (by decide),
    lower _ _ _ _ _ 2 r 0 (by decide) (by decide),
    lower _ _ _ _ _ 3 r 0 (by decide) (by decide)]
  ring

theorem total_one (r : ℕ) : total p E ℓ' B q r 1 = row p E ℓ' B q 1 r 1 := by
  rw [total,lower _ _ _ _ _ 2 r 1 (by decide) (by decide),
    lower _ _ _ _ _ 3 r 1 (by decide) (by decide)]
  ring

theorem total_two (r : ℕ) :
    total p E ℓ' B q r 2 = row p E ℓ' B q 1 r 2 + 2*row p E ℓ' B q 2 r 2 := by
  rw [total,lower _ _ _ _ _ 3 r 2 (by decide) (by decide)]
  ring

theorem total_simple (r : ℕ) :
    Pole.Poly (total p E 0 0 q r 1 * (1-X)) := by
  rw [total_one,row,logRow,determinant_joint]
  exact Joint.simple_all p E 0 0 q r

end Turns.Reversal.Straight.First.Face.Std

