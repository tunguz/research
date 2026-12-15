import EvansChain
import EvansHorizon

/-! Pass the five columns from a singular collar to the first ordinary
panel. Rows 0–9 are amplitude entries, rows 10–19 are derivative entries.
Each radius bounds a complete jet in its product maximum norm. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans

def pack (Z : Fin 5 → Rate → Horizon.Jet) (s : Rate) : Plane :=
  Matrix.of fun i j => Fin.append (Z j s).1 (Z j s).2 i

theorem pack_top (Z : Fin 5 → Rate → Horizon.Jet) (s : Rate) (i : Fin 10) (j : Fin 5) :
    pack Z s (Fin.castAdd 10 i) j = (Z j s).1 i :=
  Fin.append_left _ _ i

theorem pack_bottom (Z : Fin 5 → Rate → Horizon.Jet) (s : Rate) (i : Fin 10) (j : Fin 5) :
    pack Z s (Fin.natAdd 10 i) j = (Z j s).2 i :=
  Fin.append_right _ _ i

theorem pack_cont {Z : Fin 5 → Rate → Horizon.Jet} (hc : ∀ j, Continuous (Z j)) :
    Continuous (pack Z) := by
  apply continuous_matrix
  intro i j
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left u =>
    simp only [pack_top]
    exact (continuous_apply u).comp (hc j).fst
  | right u =>
    simp only [pack_bottom]
    exact (continuous_apply u).comp (hc j).snd

def collarBox (T : Fin 5 → Rate → Horizon.Jet) (r : Fin 5 → Rate → ℝ)
    (s : Rate) : Enclosure 20 5 :=
  ⟨pack T s, Matrix.of fun _ j => r j s⟩

theorem pack_bound {Z T : Fin 5 → Rate → Horizon.Jet} {r : Fin 5 → Rate → ℝ}
    (hr : ∀ i s, ‖Z i s - T i s‖ ≤ r i s) (s : Rate) :
    (collarBox T r s).Contains (pack Z s) := by
  intro i j
  change |pack Z s i j - pack T s i j| ≤ r j s
  have h := hr j s
  rw [Prod.norm_def] at h
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left u =>
    rw [pack_top, pack_top, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Z j s - T j s).1 u).trans (max_le_iff.mp h).1
  | right u =>
    rw [pack_bottom, pack_bottom, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Z j s - T j s).2 u).trans (max_le_iff.mp h).2

def launch (Z T : Fin 5 → Rate → Horizon.Jet) (r : Fin 5 → Rate → ℝ)
    (hc : ∀ i, Continuous (Z i)) (hr : ∀ i s, ‖Z i s - T i s‖ ≤ r i s)
    (panels : Chain) (convert : Rate → Transfer.Sq) (convert_cont : Continuous convert) : Leg where
  start := pack Z
  startBox := collarBox T r
  start_cont := pack_cont hc
  init := pack_bound hr
  panels := panels
  convert := convert
  convert_cont := convert_cont

#print axioms launch
end PC3461.Evans
end
