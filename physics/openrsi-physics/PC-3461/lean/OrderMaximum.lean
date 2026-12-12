import OrderScale

/- The supremum over genuine non-affine solutions is trapped between
two explicit sequences converging to the universal bound. These results
do not require assuming that the supremum is attained. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open scoped ContDiff
open Bifurcation.AxisBounds Sturm

namespace Barrier
variable {u : Root} {W f g : ℝ → ℝ} {n : ℕ} {s x : ℝ}

open Bifurcation

def feasible (n : ℕ) := {K : ℝ | ∃ u : Root, nonlinear u ∧ order u=n ∧ u.val.2.2=K}
def top (n : ℕ) := sSup (feasible n)

theorem lower_range (n : ℕ) : Ioo 0 (Sturm.level n) ⊆ feasible n := by
  intro K i
  obtain ⟨v,_,l⟩ := fiber_pair i.1 i.2
  obtain ⟨A,a⟩ := fixed_arc (u:=v) (n:=n) (K:=K) (by rw [l]; exact mem_insert _ _) i.2
  obtain ⟨δ,p,h⟩ := a.both univ univ_mem
  obtain ⟨u,_,y,e,r,_⟩ := h (δ/2) ⟨by linarith,by linarith⟩ (by linarith)
  exact ⟨u,y,e,r⟩

theorem upper_range (n : ℕ) : feasible n ⊆ Ioo 0 (ceiling n) := by
  rintro _ ⟨u,h,rfl,rfl⟩
  exact ⟨twist u,nonlinear_bound h⟩

theorem envelope (n : ℕ) : Sturm.level n≤top n ∧ top n≤ceiling n ∧ ceiling n<32/729 := by
  have p := (levels.2.1 n).1
  have b : BddAbove (feasible n) := ⟨ceiling n,fun _ i => (upper_range n i).2.le⟩
  refine ⟨?_,csSup_le ((nonempty_Ioo.mpr p).mono (lower_range n))
    (fun _ i => (upper_range n i).2.le),?_⟩
  · by_contra! e
    obtain ⟨x,j,k⟩ := exists_between (max_lt p e)
    exact (le_max_right _ _ |>.trans_lt j).not_ge (le_csSup b
      (lower_range n ⟨(le_max_left _ _).trans_lt j,k⟩))
  have h : (1:ℝ)<(1+distance n^2)^3 := one_lt_pow₀
    (lt_add_of_pos_right _ (sq_pos_of_pos (distance_pos n))) (by decide)
  exact div_lt_self (by norm_num) h

theorem top_limit : Tendsto top atTop (𝓝 (32/729)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le levels.2.2 tendsto_const_nhds
    (fun n => (envelope n).1) (fun n => ((envelope n).2.1.trans_lt (envelope n).2.2).le)

theorem comparison_scale {a b : ℝ} (p : a<3/49) (q : 125/3<b) :
    ∀ᶠ n : ℕ in atTop, a<scaled top n ∧ scaled top n<b := by
  filter_upwards [ceiling_scale.eventually (lt_mem_nhds p),level_scale.eventually (gt_mem_nhds q)]
    with m h i
  have d := envelope m
  have l : Antitone (fun k => (m:ℝ)^4*deficit k) := by
    intro x y j
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold deficit
    linarith
  exact ⟨h.trans_le (l d.2.1),(l d.1).trans_lt i⟩

#print axioms lower_range
#print axioms upper_range
#print axioms envelope
#print axioms top_limit
#print axioms comparison_scale
end Barrier
end PC3461.Nodal
end
