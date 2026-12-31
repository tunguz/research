import Turns.ReversalMixedWalk
/-!
# Common-turn transfer on the order-thirty lattice box

Each digit is centered at 31 and occupies six bits. The implicit boundary
lies at distance strictly larger than any displacement used in the proof.
-/
namespace Turns.Reversal.Packed
open ReversalMixed.Walks
variable {R : Type*} [CommRing R]

def inputsX (x : Fin 8 → R) : Inputs R :=
  ⟨x 0,x 1,2*x 2,x 3,x 4,2*x 2^2,x 5,x 6,x 7⟩

def newDist (x : ℕ) := (x-31)+(31-x)
def newOrigin := 31+64*31+4096*31

def newSuffix (p : Inputs R) : ℕ → ℕ → ℕ → Vec R
  | 0, d, u =>
    if d == newOrigin then next p u one zero zero zero zero zero else zero
  | n+1, d, u =>
    match d+1 with
    | 0 => zero
    | d+1 =>
    if newDist (d%64) + newDist (d/64%64) + newDist (d/4096) > n+1 then zero else
    next p u (newSuffix p n (d+1) 0) (newSuffix p n (d-1) 1)
      (newSuffix p n (d+64) 2) (newSuffix p n (d-64) 3)
      (newSuffix p n (d+4096) 4) (newSuffix p n (d-4096) 5)

def newRoot (p : Inputs R) (n : ℕ) := newSuffix p (2*n-1) (newOrigin+1) 0

end Turns.Reversal.Packed
