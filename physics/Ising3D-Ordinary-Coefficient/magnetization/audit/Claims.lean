import Magnetization

/-!
# Independent statements of the main claims

Only the LLQS finite partition function and the polynomial are used in
the definitions below. The model, both limiting operations, the signed
normalization, the two index sets, and the rate are written out here. Each
supremum has a least-upper-bound proof to rule out a default value of sSup.
-/

open Filter Topology
noncomputable section
namespace PaperAudit

def pressure (K h : ℝ) : ℝ :=
  limUnder atTop (fun L : ℕ =>
    Real.log (IsingGalois.torusPartitionFn (L + 1) K h) / ((L : ℝ) + 1)^3)

def spin (K h : ℝ) := deriv (pressure K) h
def sp (K : ℝ) := limUnder (𝓝[>] (0:ℝ)) (spin K)
def target (y : ℝ) := if y = 0 then 1 else sp (-(Real.log y)/4)
def changes (h : ℝ) := (fun K => spin K h - sp K) '' Set.Ici (0:ℝ)
def value (n k : ℕ) : ℝ :=
  2 * ((IsingGalois.Bpoly n).coeff k : ℝ) /
    (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ))
def errors (n : ℕ) : Set ℝ :=
  (fun y : ℝ => |value n ⌊(n:ℝ)*y/(1-y)⌋₊ - target y|) '' Set.Ico (0:ℝ) 1
def gridErrors (n : ℕ) : Set ℝ :=
  Set.range (fun k : ℕ => |value n k - target ((k:ℝ) / (n+k))|)

open IsingGalois Magnetization

private theorem pressure_eq (y : ℝ) : pressure (couplingOf y) = pressure3D y := by
  funext h
  simp only [pressure, pressure3D, finitePressure, Nat.cast_add, Nat.cast_one]

private theorem spin_eq (y : ℝ) : spin (couplingOf y) = magnetization y := by
  funext h
  rw [spin, pressure_eq]
  rfl

private theorem sp_eq (y : ℝ) : sp (couplingOf y) = spontaneousMag y := by
  rw [sp, spin_eq]
  rfl

private theorem inverse (K : ℝ) : couplingOf (Real.exp (-4*K)) = K := by
  rw [couplingOf, Real.log_exp]
  ring

private theorem target_eq (y : ℝ) : target y = M y := by
  rw [target, M, show -(Real.log y)/4 = couplingOf y by unfold couplingOf; ring, sp_eq]

private theorem changes_eq (h : ℝ) :
    changes h = (fun K => magnetization (Real.exp (-4*K)) h -
      spontaneousMag (Real.exp (-4*K))) '' Set.Ici (0:ℝ) := by
  simp_rw [← spin_eq, ← sp_eq, inverse]
  rfl

private theorem response_eq (h : ℝ) : response h = sSup (changes h) := by
  rw [changes_eq, response_couplings]

/-- All three operations refer to actual limits, even at K = 0. -/
theorem physical_limits {K : ℝ} (hK : 0 ≤ K) :
    (∀ h : ℝ, Tendsto (fun L : ℕ =>
      Real.log (torusPartitionFn (L+1) K h) / ((L:ℝ)+1)^3)
      atTop (𝓝 (pressure K h))) ∧
    (∀ h : ℝ, 0 < h → HasDerivAt (pressure K) (spin K h) h) ∧
    Tendsto (spin K) (𝓝[>] 0) (𝓝 (sp K)) := by
  let y := Real.exp (-4*K)
  have hy : y ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have e : K = couplingOf y := (inverse K).symm
  rw [e, pressure_eq, spin_eq, sp_eq]
  refine ⟨fun h => ?_, fun h hh => ?_, (zero_field_remainder y hy.1 hy.2).1⟩
  · simpa only [finitePressure, Nat.cast_add, Nat.cast_one] using
      pressure_in_magnetic_field.1 y hy h
  · exact (magnetization_formula y hy.1 hy.2 h hh.ne').2.differentiableAt.hasDerivAt

theorem endpoints : target 0 = 1 ∧ target 1 = 0 := by
  exact ⟨by simp [target], by rw [target_eq, hot (by norm_num) le_rfl]⟩

theorem response_lub {h : ℝ} (hh : 0 < h) :
    IsLUB (changes h) (sSup (changes h)) := by
  have hm : (changes h).Nonempty := ⟨_,0,Set.self_mem_Ici,rfl⟩
  refine isLUB_csSup hm ?_
  rw [changes_eq]
  refine ⟨response h, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  have hK' : 0 ≤ K := hK
  exact le_response ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩ hh

/-- Boxed equation of Section 1 in K coordinates. -/
theorem boxed {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n : ℕ =>
      let k := ⌊(n:ℝ) / (Real.exp (4*K)-1)⌋₊
      2 * ((Bpoly n).coeff k : ℝ) /
        (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ)))
      atTop (𝓝 (sp K)) := by
  have h := spontaneous_magnetization hK
  rwa [← sp_eq, inverse] at h

theorem uniform_error :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      IsLUB (errors n) (sSup (errors n)) ∧
      sSup (errors n) ≤ A * sSup (changes (1 / Real.sqrt n)) ∧
      A * sSup (changes (1 / Real.sqrt n)) ≤
        B * ((n:ℝ)^(-(1:ℝ)/10) * (1 + Real.log n)^((2:ℝ)/5)) := by
  obtain ⟨A,B,hA,hB,h⟩ := ordinary_coefficient
  refine ⟨A,B,hA,hB,fun n hn => ?_⟩
  rw [← response_eq]
  have hm : (errors n).Nonempty :=
    (Set.nonempty_Ico.mpr (show (0:ℝ) < 1 by norm_num)).image _
  have hu : A * response (1 / Real.sqrt n) ∈ upperBounds (errors n) := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [value, entry_formula, column, target_eq] using (h n hn).1 y hy
  exact ⟨isLUB_csSup hm ⟨_,hu⟩, csSup_le hm hu, (h n hn).2⟩

theorem grid_error :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      IsLUB (gridErrors n) (sSup (gridErrors n)) ∧
      sSup (gridErrors n) ≤ B * ((n:ℝ)^(-(1:ℝ)/10) * (1 + Real.log n)^((2:ℝ)/5)) := by
  obtain ⟨B,hB,h⟩ := grid_estimate
  refine ⟨B,hB,fun n hn => ?_⟩
  have hm : (gridErrors n).Nonempty := Set.range_nonempty _
  have hu : B * rate n ∈ upperBounds (gridErrors n) := by
    rintro _ ⟨k,rfl⟩
    simpa only [value, entry_formula, node, target_eq] using h n hn k
  exact ⟨isLUB_csSup hm ⟨_,hu⟩, csSup_le hm hu⟩

theorem appendix_A :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      0 ≤ sSup (changes h) ∧
      sSup (changes h) ≤ C * (h^((1:ℝ)/5) * Real.log (Real.exp 1 / h)^((2:ℝ)/5)) := by
  obtain ⟨C,hC,hb⟩ := field_response_estimate
  refine ⟨C,hC,fun h hh h1 => ?_⟩
  rw [← response_eq]
  exact hb h ⟨hh,h1⟩

end PaperAudit

#print axioms PaperAudit.physical_limits
#print axioms PaperAudit.endpoints
#print axioms PaperAudit.response_lub
#print axioms PaperAudit.boxed
#print axioms PaperAudit.uniform_error
#print axioms PaperAudit.grid_error
#print axioms PaperAudit.appendix_A
