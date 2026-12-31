import Turns.ReversalSharedUbPoly
import Turns.ReversalSharedUbData

/-! The 17 exact transformed moments and their weight-12 truncations. -/
namespace Turns.Reversal.Ub
open Shared.Ux (X Mon Weight eval)
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000
set_option Elab.async false

def raw : ℕ → Poly
  | 0 => p4
  | 1 => p6
  | 2 => p8
  | 3 => p10
  | 4 => p12
  | 5 => p14
  | 6 => p16
  | 7 => p18
  | 8 => p20
  | 9 => p22
  | 10 => p24
  | 11 => p26
  | 12 => p28
  | 13 => p30
  | 14 => p32
  | 15 => p34
  | 16 => p36
  | _ => []

def cut : ℕ → Poly
  | 0 => p4cut
  | 1 => p6cut
  | 2 => p8cut
  | 3 => p10cut
  | 4 => p12cut
  | 5 => p14cut
  | 6 => p16cut
  | 7 => p18cut
  | 8 => p20cut
  | 9 => p22cut
  | 10 => p24cut
  | 11 => p26cut
  | 12 => p28cut
  | 13 => p30cut
  | 14 => p32cut
  | 15 => p34cut
  | 16 => p36cut
  | _ => []

theorem cut_eq : ∀ k : ℕ, (raw k).filterMap (Mon.keep w 12) = cut k
  | 0 => check4
  | 1 => check6
  | 2 => check8
  | 3 => check10
  | 4 => check12
  | 5 => check14
  | 6 => check16
  | 7 => check18
  | 8 => check20
  | 9 => check22
  | 10 => check24
  | 11 => check26
  | 12 => check28
  | 13 => check30
  | 14 => check32
  | 15 => check34
  | 16 => check36
  | _+17 => rfl

def row {K : Type*} [NormedField K] (D t r j : K) (k : ℕ) := eval ⟨D,t,r,0,j⟩ (raw k)

end Turns.Reversal.Ub
