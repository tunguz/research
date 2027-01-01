import RVPoint
import RVWeight
import RVWindow
import RVMass
import RVFinite
import RVNorm

/-! Compare a compact exponential tilt with the homogeneous critical
response. First exhaust the free volume at fixed mesh and fixed buffer.
The resulting bound has one constant for every buffer and every mesh. -/

noncomputable section
namespace Ising3D
open Filter IsingI.Magnetic QFTModel.Ising3D
open scoped Topology

def rvProbe (ν : CriticalState) (p : NormalizationTest) (n : ℕ) : ℝ :=
  normalization ν p (n : ℝ)⁻¹

def rvResponse (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  homogeneous (((n : ℝ)^3 * u n)⁻¹) / u n

theorem rv_buffer (ν : CriticalState) (p : NormalizationTest)
    {f : RealTest} (hf : HasCompactSupport ⇑f) (hf0 : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
      ∃ q : RealTest, HasCompactSupport ⇑q ∧ ∀ n : ℕ, 0 < n → 0 < rvProbe ν p n →
      |tilted (normalizedFieldLaw ν p (n : ℝ)⁻¹) f q -
        rvMass (n : ℝ)⁻¹ f * rvResponse (rvProbe ν p) n| ≤
        rvMass (n : ℝ)⁻¹ f * (C * rvUnit ν (L*n) / rvProbe ν p n) := by
  obtain ⟨C,hC,herr⟩ := rv_point ν
  refine ⟨C,hC,fun L hL => ?_⟩
  obtain ⟨q,hq,hw⟩ := rv_window f hf L
  refine ⟨q,hq,fun n hn hu => ?_⟩
  let a := (n : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let u := rvProbe ν p n
  let h := a^3 / u
  have hh : 0 ≤ h := (div_pos (pow_pos ha 3) hu).le
  have hs : rvResponse (rvProbe ν p) n = homogeneous h / u := by
    simp only [rvResponse, h, a, inv_pow, div_eq_mul_inv, mul_inv, u]
  rw [hs]
  have ht := tendsto_rvMean ν p ha hf hq
  refine le_of_tendsto ((ht.sub_const (rvMass a f * (homogeneous h / u))).abs) ?_
  filter_upwards [rv_mass_box ha hf, hw n hn] with N hmass hwin
  refine rv_weight hu ha f q hf0 N hmass ?_
  intro x hx
  obtain ⟨hin,heq⟩ := hwin x hx
  refine herr N x (L*n) (Nat.mul_pos hL hn) hin h hh _ ?_
  intro y hy
  change h * q (latticePoint (n : ℝ)⁻¹ y.val) = h
  exact (congrArg (h * ·) (heq y hy)).trans (mul_one h)

end Ising3D
#print axioms Ising3D.rv_buffer
