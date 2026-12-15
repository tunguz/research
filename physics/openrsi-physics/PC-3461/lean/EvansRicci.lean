import EvansChart
import EvansPhysicalData
import EvansCodazziData

/-! Lowered Riemann tensor in five coordinates. The same expression
is used on real numbers and on first variations. The last two indices
of the metric derivatives are the metric indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Evans.Symbol

abbrev Idx := Fin 5
abbrev Field (A : Type) := Idx → Idx → A

structure Tensor (A : Type) where
  g : Field A
  inv : Field A
  d : Idx → Field A
  dd : Idx → Idx → Field A

def add5 {A : Type} [Add A] (f : Idx → A) :=
  f 0 + f 1 + f 2 + f 3 + f 4

namespace Tensor
variable {A : Type} [Add A] [Sub A] [Mul A] (T : Tensor A) (half : A)

def low (a b c : Idx) := half * (T.d b a c + T.d c a b - T.d a b c)

def up (a b c : Idx) := add5 fun k => T.inv a k * T.low half k b c

def riemann (a b c d : Idx) :=
  half * (T.dd b c a d + T.dd a d b c - T.dd b d a c - T.dd a c b d) +
  add5 (fun k => T.low half k b c * T.up half k a d - T.low half k b d * T.up half k a c)

def vacuum (four : A) (i j : Idx) :=
  add5 (fun a => add5 (fun c => T.inv a c * T.riemann half a i c j)) + four * T.g i j
end Tensor

structure Var (A : Type) where
  base : A
  change : A

namespace Var
variable {A : Type}

instance [Add A] : Add (Var A) := ⟨fun x y => ⟨x.base+y.base,x.change+y.change⟩⟩
instance [Sub A] : Sub (Var A) := ⟨fun x y => ⟨x.base-y.base,x.change-y.change⟩⟩
instance [Mul A] [Add A] : Mul (Var A) :=
  ⟨fun x y => ⟨x.base*y.base,x.change*y.base+x.base*y.change⟩⟩

end Var

def diff (f : Function2) (i : Idx) : Scalar :=
  match i.val with
  | 2 => f.dm
  | 4 => f.dr
  | _ => 0

def second (f : Function2) (i j : Idx) : Scalar :=
  match i.val, j.val with
  | 2,2 => f.dmm
  | 2,4 | 4,2 => f.drm
  | 4,4 => f.drr
  | _,_ => 0

abbrev Dir := Fin 20

def top (i j : Idx) : Dir → Function2 :=
  Fin.append (orient i j) (fun _ : Fin 10 => 0)
def bottom (i j : Idx) : Dir → Function2 :=
  Fin.append (fun _ : Fin 10 => 0) (orient i j)

def velocity (i j : Idx) (t : Dir) (a : Idx) : Scalar :=
  match a.val with
  | 0 => Scalar.w * (top i j t).v
  | 2 => (top i j t).dm
  | 4 => (top i j t).dr + (bottom i j t).v * Scalar.inv {r := 1}
  | _ => 0

def acceleration (i j : Idx) (t : Dir) : Scalar :=
  let f := top i j t
  let g := bottom i j t
  let e := Scalar.sum fun l : Fin 10 =>
    (orient i j l).v * (evolution (Fin.natAdd 10 l) t).expr
  f.drr + 2*g.dr * Scalar.inv {r := 1} + (e-g.v)*Scalar.inv {r := 2}

def hessian (i j : Idx) (t : Dir) (a b : Idx) : Scalar :=
  match a.val, b.val with
  | 0,_ => Scalar.w * velocity i j t b
  | _,0 => Scalar.w * velocity i j t a
  | 2,2 => (top i j t).dmm
  | 2,4 | 4,2 => (top i j t).drm + (bottom i j t).dm * Scalar.inv {r := 1}
  | 4,4 => acceleration i j t
  | _,_ => 0

def inverseChange (t : Dir) (i j : Idx) :=
  -(add5 fun k => metInv i k * add5 fun l => (top k l t).v * metInv l j)

def variation (t : Dir) : Tensor (Var Scalar) where
  g i j := ⟨(met i j).v,(top i j t).v⟩
  inv i j := ⟨metInv i j,inverseChange t i j⟩
  d a i j := ⟨diff (met i j) a,velocity i j t a⟩
  dd a b i j := ⟨second (met i j) a b,hessian i j t a b⟩

def contracted (t : Dir) : Field (Var Scalar) :=
  (variation t).vacuum ⟨Scalar.rat 1 2,0⟩ ⟨4,0⟩

def constraintForm (i j : Idx) : Idx → Scalar := fun k =>
  let b := 4*(1-3*Scalar.m^2)
  let ir := Scalar.inv {r := 1}
  let ix := Scalar.inv {x := 1}
  let A := 5*Scalar.r+26
  let h := Scalar.rat 1 2 * ir
  match min i.val j.val, max i.val j.val, k.val with
  | 4,4,4 => -b * Scalar.rat 1 6 * ir^2
  | 0,4,0 | 1,4,1 => b*h
  | 2,4,2 => Scalar.m * ir
  | 3,4,1 => (Scalar.m*b*Scalar.rat 1 2 - Scalar.rat 2 3 * Scalar.m*(1-Scalar.m^2))*h
  | 3,4,3 => Scalar.rat 8 3 * Scalar.m*(1-Scalar.m^2)*h
  | _,4,_ => 0
  | _,_,4 => b * (met i j).v * A * ix * Scalar.rat 1 3
  | _,_,_ => 0

def predicted (t : Dir) (i j : Idx) : Scalar :=
  add5 fun k => constraintForm i j k * (codazzi k t).expr

def layout : Layout := ⟨2^384,44,3⟩
def correct (t : Dir) (i j : Idx) : Bool :=
  Scalar.equal layout (contracted t i j).change (predicted t i j)

theorem add5_real (f : Idx → ℝ) : add5 f = ∑ k, f k := by
  simp [add5,Idx,Fin.sum_univ_succ]; ring

#print axioms add5_real
end PC3461.Evans.Symbol
