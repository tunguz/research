import Turns.ReversalSharedRec

/-!
# Transverse symmetry reduction of the packed shared recurrence

The two transverse reflections and exchange of transverse coordinates all
fix the positive first ray. Every lookup is allowed to apply these symmetries
conditionally. Correctness does not require uniqueness of representatives.
-/
namespace Turns.Reversal.Shared.Packing
open Walk
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

inductive Flip where
  | Y
  | Z
  | S

namespace Flip

def site : Flip → Site → Site
  | .Y, x => ![x 0, -x 1, x 2]
  | .Z, x => ![x 0, x 1, -x 2]
  | .S, x => ![x 0, x 2, x 1]

def ray : Flip → Ray → Ray
  | .Y, (i,b) => (i, if i = 1 then !b else b)
  | .Z, (i,b) => (i, if i = 2 then !b else b)
  | .S, (i,b) => (![0,2,1] i,b)

def pos : Flip → ℕ → ℕ
  | .Y, d => d%128 + 128*(126-d/128%128) + 16384*(d/16384)
  | .Z, d => d%128 + 128*(d/128%128) + 16384*(126-d/16384)
  | .S, d => d%128 + 128*(d/16384) + 16384*(d/128%128)

def dir : Flip → ℕ → ℕ
  | .Y, 2 => 3
  | .Y, 3 => 2
  | .Z, 4 => 5
  | .Z, 5 => 4
  | .S, 2 => 4
  | .S, 3 => 5
  | .S, 4 => 2
  | .S, 5 => 3
  | _, u => u

variable (g : Flip)

lemma invol : Function.Involutive g.ray := by
  rintro ⟨i,b⟩
  cases g <;> fin_cases i <;> cases b <;> rfl

lemma fix : g.ray start = start := by cases g <;> rfl

lemma rev_ray (u : Ray) : rev (g.ray u) = g.ray (rev u) := by
  rcases u with ⟨i,b⟩
  cases g <;> fin_cases i <;> cases b <;> rfl

lemma shift_step (x : Site) (u : Ray) :
    g.site (x + step u) = g.site x + step (g.ray u) := by
  rcases u with ⟨i,b⟩
  funext j
  cases g <;> fin_cases i <;> cases b <;> fin_cases j <;> simp [site,step,ray,add_comm]

lemma is_zero (x : Site) : g.site x = 0 ↔ x = 0 := by
  have he : g.site (g.site x) = x := by
    funext i
    cases g <;> fin_cases i <;> simp [site]
  have hz : g.site 0 = 0 := by
    funext i
    cases g <;> fin_cases i <;> simp [site]
  constructor
  · intro h; rwa [h,hz,eq_comm] at he
  · rintro rfl; exact hz

lemma dist_eq (x : Site) : distance (g.site x) = distance x := by
  cases g <;> simp [site,distance]; omega

lemma dir_encode (u : Ray) : g.dir (encode u) = encode (g.ray u) := by
  rcases u with ⟨i,b⟩
  cases g <;> fin_cases i <;> cases b <;> rfl

lemma pos_place (x : Site) (hx : distance x ≤ 36) :
    g.pos (place x) = place (g.site x) := by
  unfold distance at hx
  have hu : place x % 128 = (x 0 + 63).toNat ∧ place x / 128 % 128 = (x 1+63).toNat ∧
      place x / 16384 = (x 2+63).toNat := by
    unfold place
    omega
  cases g <;> simp only [pos,hu.1,hu.2.1,hu.2.2] <;> simp [place,site] <;> omega

noncomputable def perm : Equiv.Perm Ray :=
  ⟨g.ray,g.ray,g.invol,g.invol⟩

variable {R : Type*} [CommRing R] (U V W : Mat R)

omit [CommRing R] in
lemma same_rule (u v : Ray) :
    rule U W (fun _ _ => V) (g.ray u) (g.ray v) = rule U W (fun _ _ => V) u v := by
  simp [rule,g.rev_ray,g.invol.injective.eq_iff]

lemma same_block (n : ℕ) (x : Site) (u : Ray) :
    walkBlock (rule U W (fun _ _ => V)) (n+1) (g.ray u) start (step (g.ray u) - g.site x) =
      walkBlock (rule U W (fun _ _ => V)) (n+1) u start (step u - x) := by
  induction n generalizing x u with
  | zero =>
    rw [block_one,block_one]
    simp only [g.is_zero]
    have h := g.same_rule U V W u start
    rw [g.fix] at h
    rw [h]
  | succ n ih =>
    rw [block_next,block_next]
    symm
    refine Fintype.sum_equiv g.perm _ _ ?_
    intro v
    rw [show g.perm v = g.ray v by rfl, g.same_rule, ← g.shift_step, ih]

end Flip

abbrev Query := ℕ → ℕ → Quad

def adjust (g : Flip) (test : ℕ → ℕ → Bool) (f : Query) (d u : ℕ) : Quad :=
  if test d u then f (g.pos d) (g.dir u) else f d u

/-- First place a transverse ray on +Y. Make unused transverse
coordinates nonnegative and order them when both are free. -/
def canonical (f : Query) : Query :=
  adjust .S (fun _ u => u ≥ 4)
    (adjust .Y (fun d u => u == 3 || (u < 2 && d/128%128 < 63))
      (adjust .Z (fun d _ => d/16384 < 63)
        (adjust .S (fun d u => u < 2 && d/128%128 > d/16384) f)))

def suffixSym (a w : ℕ) : ℕ → ℕ → ℕ → Quad
  | 0, d, u =>
    if d == origin then next a w u one zero zero zero zero zero else zero
  | n+1, d, u =>
    match d+1 with
    | 0 => zero
    | d+1 =>
    if dist (d%128) + dist (d/128%128) + dist (d/16384) > n+1 then zero else
    let f := canonical (suffixSym a w n)
    next a w u (f (d+1) 0) (f (d-1) 1) (f (d+128) 2) (f (d-128) 3)
      (f (d+16384) 4) (f (d-16384) 5)

def rootSym (a w k : ℕ) : ℤ :=
  let p := suffixSym a w (2*k+3) (origin+1) 0
  p.a + p.d

noncomputable section

def Valid (a w n : ℕ) (f : Query) : Prop :=
  ∀ (x : Site) (u : Ray), distance x + n ≤ 36 →
    matrix (f (place x) (encode u)) =
      walkBlock (rule (A a w) (C a w) (fun _ _ => B a w)) (n+1) u start (step u - x)

variable {a w n : ℕ} {f : Query}

lemma Valid.adjusted (g : Flip) (test : ℕ → ℕ → Bool) (hf : Valid a w n f) :
    Valid a w n (adjust g test f) := by
  intro x u hx
  rw [adjust]
  split
  · rw [g.pos_place x (by omega), g.dir_encode, hf _ _ (by rwa [g.dist_eq]), g.same_block]
  · exact hf x u hx

lemma Valid.canonicalized (hf : Valid a w n f) : Valid a w n (canonical f) :=
  .adjusted _ _ (.adjusted _ _ (.adjusted _ _ (.adjusted _ _ hf)))

theorem suffixSym_valid (a w n : ℕ) : Valid a w n (suffixSym a w n) := by
  induction n with
  | zero =>
    intro x u h
    have hh := matrix_suffix a w 0 (place x) u
    rw [suffix_eq_block _ _ _ _ h] at hh
    exact hh
  | succ n ih =>
    intro x u h
    rw [suffixSym,place_dist x (by omega)]
    split
    · rw [matrix_zero]
      exact (block_outside _ _ _ _ _ (by assumption)).symm
    rw [block_next]
    let p : Ray → Quad := fun v =>
      canonical (suffixSym a w n) (advance (place x) v) (encode v)
    refine (matrix_next a w u p).trans ?_
    refine Finset.sum_congr rfl ?_
    intro v _
    have h' := (distance_step x v).1
    dsimp only [p]
    rw [advance_place x (by omega), ih.canonicalized _ _ (by omega)]

theorem rootSym_rootWith (a w k : ℕ) (hk : k ≤ 16) : rootSym a w k = rootWith a w k := by
  have h := suffixSym_valid a w (2*k+3) (step start) start
    (by rw [show distance (step start) = 1 by decide]; omega)
  rw [sub_self, ← matrix_root a w k hk] at h
  have hh := congrArg Matrix.trace h
  rw [trace_matrix, trace_matrix] at hh
  exact hh

theorem rootSym_eq (a w k : ℕ) (hk : k ≤ 16) :
    rootSym a w k =
      val 1 ((2:ℤ)^w) ((2^w)^a) ((2^w)^(a^2))
        ((2^w)^(a^3)+2*(2^w)^(a^2)*(2^w)^a) (2*k+4) :=
  (rootSym_rootWith a w k hk).trans (rootWith_eq a w k hk)

end
end Turns.Reversal.Shared.Packing
