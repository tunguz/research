import Turns.SparseBase

/-!
# Integral coefficients for the repeated root at the second scale

The variables are u, b, η, ξ, with weights 1, 1, 2, 2. Neither b nor η
has been normalized. The two remaining exponent slots are unused.
-/

namespace Turns.ReversalTriple.Exact

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def powers (u b η ξ : ℕ) : Axis.Var → ℕ
  | .a => u
  | .x => b
  | .y => η
  | .z => ξ
  | .d => 0
  | .H => 0

def C4 : Sparse.Poly := [
  (powers 0 0 2 0, 2),
  (powers 0 4 0 0, 4),
  (powers 1 1 1 0, 8),
  (powers 2 2 0 0, 8)]

def C6 : Sparse.Poly := [
  (powers 0 0 3 0, 2),
  (powers 0 2 2 0, 12),
  (powers 0 4 1 0, 24),
  (powers 0 6 0 0, 32),
  (powers 1 1 2 0, 12),
  (powers 1 3 1 0, 72),
  (powers 1 5 0 0, 48),
  (powers 2 0 2 0, 6),
  (powers 2 2 1 0, 24),
  (powers 2 4 0 0, 108),
  (powers 3 1 1 0, 24),
  (powers 3 3 0 0, 16),
  (powers 4 2 0 0, 24)]

def C8 : Sparse.Poly := [
  (powers 0 0 4 0, 6),
  (powers 0 2 3 0, 32),
  (powers 0 4 2 0, 208),
  (powers 0 6 1 0, 384),
  (powers 0 8 0 0, 180),
  (powers 1 1 3 0, 80),
  (powers 1 3 2 0, 320),
  (powers 1 5 1 0, 1280),
  (powers 1 7 0 0, 1152),
  (powers 2 0 3 0, 8),
  (powers 2 2 2 0, 432),
  (powers 2 4 1 0, 992),
  (powers 2 6 0 0, 1904),
  (powers 3 1 2 0, 48),
  (powers 3 3 1 0, 1056),
  (powers 3 5 0 0, 960),
  (powers 4 0 2 0, 12),
  (powers 4 2 1 0, 96),
  (powers 4 4 0 0, 952),
  (powers 5 1 1 0, 48),
  (powers 5 3 0 0, 64),
  (powers 6 2 0 0, 48)]

def C10 : Sparse.Poly := [
  (powers 0 0 5 0, 10),
  (powers 0 2 4 0, 140),
  (powers 0 4 3 0, 920),
  (powers 0 6 2 0, 3600),
  (powers 0 8 1 0, 4680),
  (powers 0 10 0 0, 3600),
  (powers 1 1 4 0, 180),
  (powers 1 3 3 0, 2240),
  (powers 1 5 2 0, 9600),
  (powers 1 7 1 0, 22680),
  (powers 1 9 0 0, 13680),
  (powers 2 0 4 0, 50),
  (powers 2 2 3 0, 1440),
  (powers 2 4 2 0, 13120),
  (powers 2 6 1 0, 33000),
  (powers 2 8 0 0, 35280),
  (powers 3 1 3 0, 600),
  (powers 3 3 2 0, 5760),
  (powers 3 5 1 0, 32680),
  (powers 3 7 0 0, 36880),
  (powers 4 0 3 0, 20),
  (powers 4 2 2 0, 2760),
  (powers 4 4 1 0, 10960),
  (powers 4 6 0 0, 29120),
  (powers 5 1 2 0, 120),
  (powers 5 3 1 0, 5680),
  (powers 5 5 0 0, 7840),
  (powers 6 0 2 0, 20),
  (powers 6 2 1 0, 240),
  (powers 6 4 0 0, 4360),
  (powers 7 1 1 0, 80),
  (powers 7 3 0 0, 160),
  (powers 8 2 0 0, 80)]

def C12 : Sparse.Poly := [
  (powers 0 0 6 0, 22),
  (powers 0 2 5 0, 384),
  (powers 0 4 4 0, 4212),
  (powers 0 6 3 0, 21888),
  (powers 0 8 2 0, 54648),
  (powers 0 10 1 0, 76032),
  (powers 0 12 0 0, 36544),
  (powers 1 1 5 0, 600),
  (powers 1 3 4 0, 8544),
  (powers 1 5 3 0, 67968),
  (powers 1 7 2 0, 232416),
  (powers 1 9 1 0, 368928),
  (powers 1 11 0 0, 239616),
  (powers 2 0 5 0, 108),
  (powers 2 2 4 0, 7680),
  (powers 2 4 3 0, 74352),
  (powers 2 6 2 0, 397296),
  (powers 2 8 1 0, 801648),
  (powers 2 10 0 0, 606432),
  (powers 3 1 4 0, 1752),
  (powers 3 3 3 0, 51840),
  (powers 3 5 2 0, 310944),
  (powers 3 7 1 0, 993744),
  (powers 3 9 0 0, 898272),
  (powers 4 0 4 0, 222),
  (powers 4 2 3 0, 11616),
  (powers 4 4 2 0, 185640),
  (powers 4 6 1 0, 622320),
  (powers 4 8 0 0, 898476),
  (powers 5 1 3 0, 2496),
  (powers 5 3 2 0, 38208),
  (powers 5 5 1 0, 331344),
  (powers 5 7 0 0, 477024),
  (powers 6 0 3 0, 40),
  (powers 6 2 2 0, 10608),
  (powers 6 4 1 0, 61344),
  (powers 6 6 0 0, 231120),
  (powers 7 1 2 0, 240),
  (powers 7 3 1 0, 20064),
  (powers 7 5 0 0, 38208),
  (powers 8 0 2 0, 30),
  (powers 8 2 1 0, 480),
  (powers 8 4 0 0, 14172),
  (powers 9 1 1 0, 120),
  (powers 9 3 0 0, 320),
  (powers 10 2 0 0, 120)]

end Turns.ReversalTriple.Exact
