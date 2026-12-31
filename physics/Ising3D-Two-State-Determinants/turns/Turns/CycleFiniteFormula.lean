import Turns.CycleFinitePacked
import Turns.CycleFiniteData

/-!
# Arithmetic circuits for the eighteen cyclic ideal memberships

Each input row is given in powers of d with coefficient polynomials
independent of d. This keeps the same integer representation available
before and after the elimination of the sixth row.
-/
namespace Turns.CycleFinite
open Residue MvPolynomial

def deg (n : ℕ) := n / rootExponent n

def A : Formula := .lit 1 ⟨1,0,0,0,0,0⟩
def B : Formula := .lit 1 ⟨0,1,0,0,0,0⟩
def X₁ : Formula := .lit 1 ⟨0,0,1,0,0,0⟩
def Y₁ : Formula := .lit 1 ⟨0,0,0,1,0,0⟩
def C₁ : Formula := .lit 1 ⟨0,0,0,0,1,0⟩
def D : Formula := .lit 1 ⟨0,0,0,0,0,1⟩

def numeral (n : ℕ) : Formula := .lit n ⟨0,0,0,0,0,0⟩

noncomputable def expandRow (j : ℕ) (z : Formula) : List (ℕ × Data) → Formula :=
  List.rec (.zero j) (fun l _ r =>
    .plus (.times (.data (j - 2*l.1) l.2) (.powerOf z l.1)) r)

noncomputable def rows (n : ℕ) : Poly := (expandRow (deg n) D (input n)).poly

def targetInt (q : ℤ) (n : ℕ) : ℤ :=
  if n = 18 then dividedTarget q else q * pressure n

def replacement (q : ℤ) : Formula :=
  .plus (.lit ((targetInt q 6 % 3).toNat) ⟨0,0,0,0,0,1⟩)
    (.plus (.lit 2 ⟨0,0,2,0,0,0⟩)
      (.plus (.lit 1 ⟨0,0,0,2,0,0⟩)
        (.plus (.lit 1 ⟨0,0,1,0,1,0⟩) (.lit 1 ⟨0,0,0,1,1,0⟩))))

noncomputable def gen (q : ℤ) (n : ℕ) : Formula :=
  if n = 1 then C₁ else
    .plus (expandRow (deg n) (replacement q) (input n))
      (.lit ((-targetInt q n % 3).toNat) ⟨0,0,0,0,0,deg n/2⟩)

/-- A cofactor vector is indexed by the original even pressure orders.
Index 1 is the extra generator c when this generator is allowed. -/
abbrev Vector := List (ℕ × Data)

noncomputable def combo (W : ℕ) (q : ℤ) : Vector → Formula :=
  List.rec (.zero W) fun l _ v =>
    .plus (.times (.data (W-deg l.1) l.2) (gen q l.1)) v

noncomputable def identity (W : ℕ) (q : ℤ) (v : Vector) (goal : Formula) : Formula :=
  .plus (combo W q v) (.times (numeral 2) goal)

def valid (skip : ℕ) (allow : Bool) (v : Vector) : Bool :=
  v.all fun l => (allow && (l.1 == 1)) ||
    ((4 ≤ l.1) && (l.1 ≤ 24) && (l.1 % 2 == 0) && (l.1 != skip) && (l.1 != 6))

def unitGoal : Formula := .powerOf D 12

def zeroGoal (P : Formula) : Formula := .powerOf P 15

def nzGoal (P : Formula) (m : ℕ) : Formula :=
  .times (.powerOf C₁ 11) (.powerOf (.plus P (.times (numeral m) C₁)) 11)

end Turns.CycleFinite
