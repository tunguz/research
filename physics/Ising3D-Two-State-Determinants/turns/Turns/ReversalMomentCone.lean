import Turns.ReversalMomentResidueWeight
import Turns.AxisLog
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The weighted symbol of the last pole

Variables are parameter weight, τ degree, and three independent D exponents.
The outer variable marks total parameter degree. In the normalized symbol
only the D factors are divided out. The regular Dₓ factors remain inside.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries AddMonoidAlgebra LastPole.Tensor

abbrev Ix := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev Ph (R : Type*) [CommRing R] := AddMonoidAlgebra R Ix
abbrev S (R : Type*) [CommRing R] := PowerSeries (Ph R)

variable {R : Type*} [CommRing R]

def v (i : Ix) : S R := C (AddMonoidAlgebra.single i 1)
def scalar (x : R) : S R := C (AddMonoidAlgebra.single 0 x) * X
def axis : Fin 3 → Ix := ![(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
def D (i : Fin 3) : S R := v (axis i)
def invD (i : Fin 3) : S R := v (-axis i)
def τ : S R := v (0,1,0,0,0)
def w : S R := v (1,0,0,0,0)

def symbol (x j q p e g b : R) : S R :=
  invD 0 * invD 1 * invD 2 *
  numerator
    (fun i => Hn (scalar x) (scalar j) (w^2*scalar p) (w^2*scalar e) τ (D i))
    (fun i => Un (scalar x) (scalar j) (scalar q) (w^2*scalar e)
      (2*(w^2*scalar g)) (w*scalar b) τ (D i))
    D (w^2*scalar e) (Δ (scalar x) (scalar j) τ)

theorem v_mul (i j : Ix) : (v i : S R) * v j = v (i+j) := by
  rw [v,v,v,← map_mul,single_mul_single,one_mul]

theorem invD_D (i : Fin 3) : (invD i : S R) * D i = 1 := by
  rw [invD,D,v_mul,neg_add_cancel,v]
  exact map_one _

theorem symbol_const (x j q p e g b : R) : constantCoeff (symbol x j q p e g b) = 1 := by
  have h (i : Fin 3) : constantCoeff (invD i : S R) * constantCoeff (D i) = 1 := by
    rw [← map_mul,invD_D,map_one]
  simp [symbol,numerator,core,Hn,Un,Dx,scalar]
  calc
    _ = (constantCoeff (invD 0 : S R) * constantCoeff (D 0)) *
        (constantCoeff (invD 1) * constantCoeff (D 1)) *
        (constantCoeff (invD 2) * constantCoeff (D 2)) := by ring
    _ = 1 := by rw [h,h,h,one_mul,one_mul]

end Turns.ReversalMoment.Cone
