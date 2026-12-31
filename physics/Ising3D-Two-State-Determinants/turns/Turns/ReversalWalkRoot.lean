import Turns.ReversalWalkCoords
import Turns.WalkSpin
import Turns.CubeSites
import Turns.UnitParity

/-!
# Rooting uniform matrix walks over a commutative ring

Signed permutations of the coordinate axes preserve the type of every
transition. For a single initial ray the sum of the traces therefore
gives the normalised moment integrally, even at primes dividing six.
-/
noncomputable section
namespace Turns.Reversal

open Walk MvPolynomial
variable {R : Type*} [CommRing R]

def start : Ray := (0,true)

def kind (u v : Ray) : Fin 3 := if u = v then 0 else if rev u = v then 2 else 1

omit [CommRing R] in
theorem kind_letter (A B C : Mat R) (u v : Ray) :
    letter A B C (kind u v) = rule A C (fun _ _ => B) u v := by
  unfold kind rule
  split_ifs <;> rfl

private theorem transitive (u : Ray) : ∃ g : Cube.G, Cube.rayPerm g u = start := by
  have hp : ∃ z : Ray, u.1 ≠ z.1 := by
    by_cases h : u.1 = 0
    · exact ⟨(1, true), by simp [h]⟩
    · exact ⟨(0, true), h⟩
  obtain ⟨v, hv⟩ := hp
  obtain ⟨g, ⟨he,_⟩, _⟩ := Cube.rotate_existsUnique hv
    (u' := start) (v' := (1,true)) (by decide)
  exact ⟨g,he⟩

theorem rooted (A B C : Mat R) (n : ℕ) :
    moment (rule A C (fun _ _ => B)) n =
      6 * (walkBlock (rule A C (fun _ _ => B)) n start start 0).trace := by
  let T := rule A C (fun _ _ => B)
  have he (v : Ray) : (walkBlock T n v v 0).trace =
      (walkBlock T n start start 0).trace := by
    obtain ⟨g, hg⟩ := transitive v
    rw [← hg]
    apply walkBlock_trace_equiv (Cube.rayPerm g) (Cube.sitePerm g) (Cube.step_rayPerm g)
    have hk (u v : Ray) : T (Cube.rayPerm g u) (Cube.rayPerm g v) = T u v := by
      have hr : rev (Cube.rayPerm g u) = Cube.rayPerm g (rev u) := (Cube.rotate_rev g u).symm
      simp only [T, rule, hr, (Cube.rayPerm g).injective.eq_iff]
    intro zs
    apply congrArg Matrix.trace
    have haux (u w : Ray) (xs : List Ray) :
        Spin.chain T u w xs =
        Spin.chain T (Cube.rayPerm g u) (Cube.rayPerm g w) (xs.map (Cube.rayPerm g)) := by
      induction xs generalizing u with
      | nil => simp only [Spin.chain, List.map_nil, hk]
      | cons z zs ih => rw [Spin.chain, List.map_cons, Spin.chain, hk, ← ih]
    apply haux
  change moment T n = _
  rw [moment_walkBlock]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Ray,T]

abbrev RayWord := List (Fin 3)

def expand {M : Type*} [AddCommMonoid M] (f : RayWord → M) :
    ℕ → Ray → Ray → Site → M
  | 0, u, v, d => if u = v ∧ d = 0 then f [] else 0
  | n + 1, u, v, d =>
    ∑ w : Ray, expand (fun z => f (kind u w :: z)) n w v (-step u + d)

theorem expand_block (A B C : Mat R) (n : ℕ) (u v : Ray) (d : Site) :
    walkBlock (rule A C (fun _ _ => B)) n u v d =
    expand (fun z => (z.map (letter A B C)).prod) n u v d := by
  have hmul (a : Mat R) (f : RayWord → Mat R) (n : ℕ) (u v : Ray) (d : Site) :
      expand (fun z => a * f z) n u v d = a * expand f n u v d := by
    induction n generalizing f u d with
    | zero => simp only [expand]; split <;> simp
    | succ n ih =>
      rw [expand, expand, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => ih (fun z => f (kind u w :: z)) w _
  induction n generalizing u d with
  | zero => simp [walkBlock_zero, expand]
  | succ n ih =>
    rw [walkBlock_succ, expand]
    refine Finset.sum_congr rfl ?_
    intro w _
    simp only [List.map_cons, List.prod_cons, kind_letter, ih]
    exact (hmul _ (fun z => (z.map (letter A B C)).prod) n w v _).symm

theorem expand_trace (A B C : Mat R) (n : ℕ) :
    moment (rule A C (fun _ _ => B)) n =
      6 * expand (fun z => (z.map (letter A B C)).prod.trace) n start start 0 := by
  have aux (f : RayWord → Mat R) (k : ℕ) (u v : Ray) (d : Site) :
      (expand f k u v d).trace = expand (fun z => (f z).trace) k u v d := by
    induction k generalizing f u d with
    | zero => simp only [expand]; split <;> simp
    | succ k ih =>
      rw [expand, Matrix.trace_sum, expand]
      exact Finset.sum_congr rfl fun w _ => ih (fun z => f (kind u w :: z)) w _
  rw [rooted, expand_block, aux]

theorem expand_homogeneous (f : RayWord → Poly) (s : ℕ)
    (hf : ∀ z, IsWeightedHomogeneous wt (f z) (s + z.length))
    (n : ℕ) (u v : Ray) (d : Site) :
    IsWeightedHomogeneous wt (expand f n u v d) (s+n) := by
  induction n generalizing f s u d with
  | zero =>
    rw [expand]
    split
    · exact hf []
    · exact isWeightedHomogeneous_zero ..
  | succ n ih =>
    rw [expand]
    apply IsWeightedHomogeneous.sum
    intro w _
    rw [show s+(n+1) = s+1+n by omega]
    apply ih (fun z => f (kind u w :: z)) (s+1)
    intro z
    rw [show s+1+z.length = s+(kind u w :: z).length by simp; omega]
    exact hf _

theorem expand_pq (p q : RayWord → Poly) (ρ : Poly →+* R) (t : R) (n : ℕ) (u v : Ray) (d : Site) :
    expand (fun z => ρ (p z) + ρ (q z) * t) n u v d =
      ρ (expand p n u v d) + ρ (expand q n u v d) * t := by
  induction n generalizing p q u d with
  | zero => simp only [expand]; split <;> simp
  | succ n ih =>
    rw [expand, expand, expand, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ =>
      ih (fun z => p (kind u w :: z)) (fun z => q (kind u w :: z)) w _

end Turns.Reversal
