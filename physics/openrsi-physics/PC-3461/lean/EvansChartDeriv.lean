import EvansChartVerify
import EvansRicci

/-! Partial derivatives in the five-coordinate chart. The parameter z
is an infinitesimal displacement along one coordinate line. Chart
updates outside the open patch are immaterial to the local derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter Topology
noncomputable section
namespace PC3461.Evans.Symbol

def axis (k i : Idx) : ℝ := if i = k then 1 else 0

def advance (τ : ℝ) (i : Idx) (z : ℝ) : ℝ := τ + axis 0 i*z

def slide (p : Domain) (i : Idx) (z : ℝ) : Domain :=
  let y := p.r + axis 4 i*z
  let μ := p.m + axis 2 i*z
  if h : 0 < y ∧ μ ∈ Ioo (-1:ℝ) 1 then ⟨⟨y,p.w,μ⟩,h.1,p.hw,h.2⟩ else p

@[simp] theorem advance_zero (τ : ℝ) (i : Idx) : advance τ i 0 = τ := by simp [advance]

@[simp] theorem slide_zero (p : Domain) (i : Idx) : slide p i 0 = p := by
  simp [slide,p.hr,p.hm]

@[simp] theorem slide_w (p : Domain) (i : Idx) (z : ℝ) : (slide p i z).w = p.w := by
  dsimp only [slide]
  split <;> rfl

theorem slide_local (p : Domain) (i : Idx) :
    ∀ᶠ z in 𝓝 (0:ℝ), (slide p i z).r = p.r + axis 4 i*z ∧
      (slide p i z).m = p.m + axis 2 i*z := by
  have hr : Continuous (fun z => p.r + axis 4 i*z) := by fun_prop
  have hm : Continuous (fun z => p.m + axis 2 i*z) := by fun_prop
  have hr0 : Tendsto (fun z => p.r + axis 4 i*z) (𝓝 0) (𝓝 p.r) :=
    by simpa using hr.tendsto 0
  have hm0 : Tendsto (fun z => p.m + axis 2 i*z) (𝓝 0) (𝓝 p.m) :=
    by simpa using hm.tendsto 0
  filter_upwards [hr0.eventually (lt_mem_nhds p.hr),
    hm0.eventually (Ioo_mem_nhds p.hm.1 p.hm.2)] with z h1 h2
  dsimp only [slide]
  split
  · exact ⟨rfl,rfl⟩
  next h => exact (h ⟨h1,h2⟩).elim

theorem advance_deriv (τ : ℝ) (i : Idx) :
    HasDerivAt (advance τ i) (axis 0 i) 0 := by
  simpa only [mul_one] using! (((hasDerivAt_id' (0:ℝ)).const_mul (axis 0 i)).const_add τ)

theorem slide_r (p : Domain) (i : Idx) :
    HasDerivAt (fun z => (slide p i z).r) (axis 4 i) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (axis 4 i)).const_add p.r)
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq ((slide_local p i).mono fun _ ht => ht.1)

theorem slide_m (p : Domain) (i : Idx) :
    HasDerivAt (fun z => (slide p i z).m) (axis 2 i) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (axis 2 i)).const_add p.m)
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq ((slide_local p i).mono fun _ ht => ht.2)

theorem chart_deriv (f : Function2) (p : Domain) (k : Idx) :
    HasDerivAt (fun z => f.v.val (slide p k z)) ((diff f k).val p) 0 := by
  apply (f.h _ _ _ _ (slide_r p k) (slide_m p k)).congr_deriv
  rw [slide_zero]
  fin_cases k <;> norm_num [diff,axis]

theorem chart_second (f : Function2) (p : Domain) (k l : Idx) :
    HasDerivAt (fun z => (diff f l).val (slide p k z)) ((second f k l).val p) 0 := by
  have hr := f.hr _ _ _ _ (slide_r p k) (slide_m p k)
  have hm := f.hm _ _ _ _ (slide_r p k) (slide_m p k)
  rw [slide_zero] at hr hm
  fin_cases l <;> fin_cases k <;>
    norm_num [diff,second,axis] at hr hm ⊢ <;>
    first | exact hr | exact hm | exact hasDerivAt_const _ _

#print axioms slide_local
#print axioms chart_deriv
#print axioms chart_second
end PC3461.Evans.Symbol
