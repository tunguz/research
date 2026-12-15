import EvansKerr
import EvansJetMap
import EvansWalk

/-! The five free columns on the two ends, including the exact diagonal
scalings. The outer data include the frequency-dependent TT lift. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
namespace PC3461.Evans.Pack

def axis (j i : Fin 5) : ℤ := if i = j then 1 else 0

def positions (b : Side) (j : Fin 5) : Fin 10 → Form :=
  let e := axis j
  match b with
  | .inner =>
    ![Form.zero, Form.zero, Form.zero, Form.zero, ⟨3,[(e 0,0)]⟩, ⟨2,[(e 1,0)]⟩,
      ⟨2,[(e 2,0)]⟩, ⟨36,[(-5*e 0,0)]⟩, ⟨2,[(e 3,0)]⟩, ⟨2,[(e 4,0)]⟩]
  | .outer =>
    ![⟨19,[(14*e 2+112*e 4,0)]⟩, ⟨1,[(e 0,0)]⟩, ⟨12,[(-e 2-8*e 4,4)]⟩, ⟨1,[(2*e 1,0)]⟩,
      ⟨1,[(e 2,0)]⟩, ⟨168,[(-19*e 0,4)]⟩, ⟨1,[(2*e 3,0)]⟩, ⟨1,[(4*e 4,0)]⟩,
      ⟨672,[(19*e 2+152*e 4,5), (672*(2*e 4-e 3),0)]⟩, ⟨336,[(-19*e 0-228*e 1,4)]⟩]

def initialForm (b : Side) (j : Fin 5) : Fin 20 → Form :=
  Fin.append (positions b j) (fun i => (positions b j i).scale
    (match b with | .inner => 1 | .outer => -2))

def FirstTest (b : Side) (f : Sample) (l : Values) : Prop :=
  ∀ j i, (initialForm b j i).ok f (l j i)
instance (b : Side) (f : Sample) (l : Values) : Decidable (FirstTest b f l) := by
  unfold FirstTest
  infer_instance

noncomputable section

def initialJet (b : Side) (s : Rate) (j : Fin 5) : Horizon.Jet :=
  match b with
  | .inner => Horizon.Irregular.pr (Horizon.place (basisColumn j))
  | .outer => Arb.outerInitial (basisColumn j) s

def initial (b : Side) (s : Rate) (j : Fin 5) : Vec := flatten (initialJet b s j)

theorem axis_basis (j i : Fin 5) : (axis j i : ℝ) = basisColumn j i := by
  simp [axis,basisColumn]

theorem initial_pair (b : Side) (s : Rate) (j : Fin 5) :
    let v := fun i => (positions b j i).eval s
    initialJet b s j = (v, (match b with | .inner => 1 | .outer => -2 : ℝ) • v) := by
  cases b with
  | inner =>
    let z := Horizon.scale Horizon.weights (Horizon.place (basisColumn j))
    have e : initialJet .inner s j =
        Horizon.scale (fun i => (Horizon.weights i)⁻¹) (Horizon.seed (Horizon.coeff z)) := by
      change Horizon.scale _ (Horizon.P z) = _
      rw [Horizon.projection]
    rw [e]
    ext i <;> fin_cases i <;>
      norm_num [z, positions, Form.eval, Form.zero, evaluate, Arb.mono, Horizon.place,
        Horizon.scale_apply, Horizon.seed, Horizon.spatial, Horizon.coeff, Horizon.weights,
        axis_basis] <;> ring
  | outer =>
    ext i <;> fin_cases i <;>
      norm_num [initialJet, Arb.outerInitial, Infinity.scale_apply, Infinity.seed,
        Junction.ttLift, positions, Form.eval, evaluate, Arb.mono, axis_basis] <;> ring

theorem initial_eq (b : Side) (s : Rate) (j : Fin 5) (i : Fin 20) :
    initial b s j i = (initialForm b j i).eval s := by
  rw [initial, initial_pair]
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => rw [flat_left, initialForm.eq_def, Fin.append_left]
  | right i =>
    rw [flat_right, initialForm.eq_def, Fin.append_right, Form.scale_eval]
    cases b <;> simp

theorem first_close {s : Rate} {b : Side} {f : Sample} {l : Values}
    (hf : Accurate f s) (h : FirstTest b f l) (j : Fin 5) (i : Fin 20) :
    |initial b s j i - point (l j) i| ≤ 1/10^120 := by
  have hu : Close (l j) (initial b s j) := by
    intro t
    rw [initial_eq]
    exact hf.sound (h _ _)
  exact (hu.near _).trans (by norm_num)

#print axioms initial_eq
#print axioms first_close
end
end PC3461.Evans.Pack
