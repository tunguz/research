import EvansPhysicalData
import EvansFinish

/-! Compare the two scaled systems with one physical first-order system.
The indeterminates here are y, k and λ. Only λ² is reduced modulo the
exact relation with k². No samples of y or the frequency are used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol
open Scalar

def coordinate : Side → Scalar
  | .inner => r
  | .outer => inv { r := 1 }

def signed : Side → Scalar
  | .inner => r
  | .outer => -inv { r := 1 }

def mu2 := rat 16900 2793 * Scalar.w^2

def monomial : Fin 6 → Scalar := ![1,inv {w := 1},Scalar.w,m * inv {w := 1},m,mu2]

def terms : Pack.Terms → Scalar
  | [] => 0
  | (a,j)::xs => int a * monomial j + terms xs

def form (f : Pack.Form) : Scalar := terms f.row * unitFrac f.den

def poly (b : Side) (a : Fin 20 → Pack.Form) : Scalar :=
  Scalar.sum (fun i => form (a i) * (coordinate b)^i.val)

def physicalScale (b : Side) : Fin 20 → Scalar :=
  Fin.append (fun i => rat (Pack.weights b i) 4) (fun i => match b with
  | .inner => rat (Pack.weights b i) 4 * (1 + Scalar.w * inv {r := 1})
  | .outer => rat (Pack.weights b i) 4)

def logChange (b : Side) (i : Fin 20) : Scalar :=
  match b with
  | .inner =>
    (Scalar.w * inv {r := 1} + rat 685 2184 * Scalar.w) * physicalScale .inner i -
      Fin.append (fun _ : Fin 10 => (0:Scalar)) (fun l =>
        rat (Pack.weights .inner l) 4 * (Scalar.w * inv {r := 1})) i
  | .outer => (-2) * physicalScale .outer i

def residual (b : Side) (i j : Fin 20) : Scalar :=
  let g := poly b (Pack.fullG b)
  let a := poly b (Pack.fullA b i j)
  let u := (evolution i j).apply m mu2
  let t := if i = j then logChange b i else 0
  t * g + physicalScale b i * signed b * a - u * physicalScale b j * g

def shiftLayout : Layout := ⟨2^1024,37,6⟩

def Aligned (b : Side) (i : Fin 20) : Prop := ∀ j, (residual b i j).test shiftLayout = true
instance (b : Side) (i : Fin 20) : Decidable (Aligned b i) := by unfold Aligned; infer_instance

def here (s : Rate) (y : ℝ) (hy : 0 < y) : Domain :=
  ⟨⟨y,k s,PC3461.Evans.w s⟩,hy,k_pos s,by
    obtain ⟨h,g⟩ := Arb.w_bounds s
    constructor <;> linarith⟩

theorem quadratic (s : Rate) {y : ℝ} (hy : 0 < y) :
    mu2.val (here s y hy) = (PC3461.Evans.w s)^2 := by
  simp [mu2, here]
  have ⟨ha,hb⟩ := Pack.squared s
  rw [hb,ha]; ring

#print axioms quadratic
end PC3461.Evans.Symbol
