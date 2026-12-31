import Turns.ReversalTripleCode

/-!
# Weight and coefficient bounds for the residual matrix recurrence

The first component can have one extra unit of weight. The right hand
side of a step contains at most 32 signed copies of input digits.
-/

namespace Turns.ReversalTriple.Exact

variable {K : Type*} [CommRing K] {x U V : K}

structure Good (x U V : K) (n : ℕ) (a : Col ℤ) (b : Col K) : Prop where
  f : Valid x U V (n+1) (32^n) a.f b.f
  g : Valid x U V n (32^n) a.g b.g

namespace Good

variable {n : ℕ} {a c u v w z : Col ℤ} {a' c' u' v' w' z' : Col K}

theorem empty (x U V : K) (n : ℕ) : Good x U V n zero zero :=
  ⟨Valid.zero _ _ _ _ (by positivity), Valid.zero _ _ _ _ (by positivity)⟩

theorem initial (x U V : K) (j : Bool) :
    Good x U V 0 (if j then ⟨0,1⟩ else ⟨1,0⟩)
      (if j then ⟨0,1⟩ else ⟨1,0⟩) := by
  cases j
  · exact ⟨Valid.one _ _ _ _, Valid.zero _ _ _ _ (by decide)⟩
  · exact ⟨Valid.zero _ _ _ _ (by decide), Valid.one _ _ _ _⟩

theorem step_ok (hn : n+2 ≤ 13) (ha : Good x U V n a a') (hc : Good x U V n c c')
    (hu : Good x U V n u u') (hv : Good x U V n v v') (hw : Good x U V n w w')
    (hz : Good x U V n z z') :
    Good x U V (n+1) (step radix (radix^14) (radix^196) a c u v w z)
      (step x U V a' c' u' v' w' z') := by
  have he : n+1 ≤ 13 := by omega
  have sum := ((hu.g.add hv.g).add hw.g).add hz.g
  have hs := sum.mulU he
  have hS := (((hs.mulX hn).add (hs.enlarge (by omega) le_rfl)).add (sum.mulV hn)).twice
  have hA := ((ha.f.twice.enlarge (m := n+2) (by omega) le_rfl).add (hc.f.mulX hn)).sub
    (hc.f.enlarge (by omega) le_rfl)
  have hcX := hc.g.mulX he
  have hB := ((hcX.mulX hn).sub (hcX.twice.enlarge (by omega) le_rfl)).add
    (hc.g.enlarge (by omega) le_rfl)
  have hf := (hA.sub hB).add hS
  have hg := ((((ha.g.mulX he).twice.add hc.f).add hcX).sub
    (hc.g.enlarge (by omega) le_rfl)).add hs.twice
  constructor
  · exact hf.enlarge le_rfl (by rw [pow_succ]; linarith)
  · exact hg.enlarge le_rfl (by rw [pow_succ]; have hh : (0 : ℤ) ≤ 32^n := (by positivity); linarith)

theorem join_ok (hn : n+2 ≤ 13) (j : ℕ) (ha : Good x U V n a a') (hc : Good x U V n c c')
    (hu : Good x U V n u u') (hv : Good x U V n v v') (hw : Good x U V n w w')
    (hz : Good x U V n z z') :
    Good x U V (n+1) (join radix (radix^14) (radix^196) j a c u v w z)
      (join x U V j a' c' u' v' w' z') := by
  unfold join
  split <;> apply step_ok hn <;> assumption

theorem suffix_ok (x U V : K) (j : Bool) (n d u : ℕ) (hn : n ≤ 11) :
    Good x U V (n+1) (suffix radix (radix^14) (radix^196) j n d u)
      (suffix x U V j n d u) := by
  induction n generalizing d u with
  | zero =>
    rw [suffix, suffix]
    split
    · exact join_ok (by decide) u (initial _ _ _ _) (empty _ _ _ _) (empty _ _ _ _)
        (empty _ _ _ _) (empty _ _ _ _) (empty _ _ _ _)
    · exact empty _ _ _ _
  | succ n ih =>
    rw [suffix, suffix]
    split
    · exact empty _ _ _ _
    · apply join_ok (by omega) u <;> apply ih <;> omega

theorem run_ok (x U V : K) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 12) :
    Valid x U V 13 (2^70) (run radix (radix^14) (radix^196) n) (run x U V n) := by
  have hf := (suffix_ok x U V false (n-1) (origin+1) 0 (by omega)).f
  have hg := (suffix_ok x U V true (n-1) (origin+1) 0 (by omega)).g
  apply (hf.add (hg.enlarge (by omega) le_rfl)).enlarge (by omega)
  have h : (32:ℤ)^(n-1+1) ≤ 32^12 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end Good
end Turns.ReversalTriple.Exact
