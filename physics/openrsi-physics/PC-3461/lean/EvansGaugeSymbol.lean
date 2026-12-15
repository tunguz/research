import EvansLieBases

/-! A general displacement has five free functions of radius. At a point
only their derivatives through order three enter the linearized equation.
The four blocks below are the coefficients of these ordinary derivatives. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans.Symbol

def fourBlocks {A : Type} (a b c d : Idx → A) : Dir → A :=
  Fin.append (Fin.append a b) (Fin.append c d)

def putPair {A : Type} [OfNat A 0] (r : ℕ) (a b : Idx → A) : Dir → A :=
  match r with
  | 0 => fourBlocks a b (fun _ => 0) (fun _ => 0)
  | 1 => fourBlocks (fun _ => 0) a b (fun _ => 0)
  | _ => fourBlocks (fun _ => 0) (fun _ => 0) a b

def row (i j : Idx) (t : Dir) (r : ℕ) (f : Function2 → Scalar) :=
  putPair r (fun l => f (B0 i j l) + Scalar.w * f (B1 i j l))
    (fun l => f (B2 i j l)) t

def lineD (i j : Idx) (t : Dir) (k : Idx) :=
  let R := row i j t
  match k.val with
  | 0 => Scalar.w * R 0 Function2.v
  | 2 => R 0 Function2.dm
  | 4 => R 0 Function2.dr + R 1 Function2.v
  | _ => 0

def lineDD (i j : Idx) (t : Dir) (k l : Idx) :=
  let R := row i j t
  match k.val,l.val with
  | 0,_ => Scalar.w * lineD i j t l
  | _,0 => Scalar.w * lineD i j t k
  | 2,2 => R 0 Function2.dmm
  | 2,4 | 4,2 => R 0 Function2.drm + R 1 Function2.dm
  | 4,4 => R 0 Function2.drr + 2 * R 1 Function2.dr + R 2 Function2.v
  | _,_ => 0

def lieChange (t : Dir) (i j : Idx) :=
  -(add5 fun k => metInv i k * add5 fun l => row k l t 0 Function2.v * metInv l j)

def lieVariation (t : Dir) : Tensor (Var Scalar) where
  g i j := ⟨(met i j).v,row i j t 0 Function2.v⟩
  inv i j := ⟨metInv i j,lieChange t i j⟩
  d a i j := ⟨diff (met i j) a,lineD i j t a⟩
  dd a b i j := ⟨second (met i j) a b,lineDD i j t a b⟩

def pureCheck (t : Dir) (i j : Idx) :=
  ((lieVariation t).vacuum ⟨Scalar.rat 1 2,0⟩ ⟨4,0⟩ i j).change.test ⟨2^384,44,4⟩

theorem row_symm (i j : Idx) (t : Dir) : row i j t = row j i t := by
  have ha : B0 i j = B0 j i := funext (B0_symm i j)
  have hb : B1 i j = B1 j i := funext (B1_symm i j)
  have hc : B2 i j = B2 j i := funext (B2_symm i j)
  funext r f
  simp only [row,ha,hb,hc]

#print axioms row_symm
end PC3461.Evans.Symbol
