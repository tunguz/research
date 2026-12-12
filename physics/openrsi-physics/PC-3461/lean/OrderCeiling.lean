import OrderPicone

/- Every order n is separated from the universal spin ceiling by a
fully explicit rational gap of order (n+1)^(-4), for actual non-affine
solutions and for all resonances. -/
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

variable {a b : ℝ}

theorem Mode.between (h : Mode u W) (v : Test u n f)
    (l : threshold (distance n)≤u.val.2.2) (p : a<b)
    (i : a ∈ segment u) (j : b ∈ segment u) (x : f a=0) (y : f b=0)
    (r : ∀ z ∈ Ioo a b, f z≠0) : ∃ z ∈ Sturm.zeros 0 (extent u) W, z ∈ Ioo a b := by
  by_contra! k
  have w (z : ℝ) (e : z ∈ Ioo a b) : DifferentiableAt ℝ (comparison u W f) z ∧
      0<deriv (comparison u W f) z := by
    have t := Ioo_subset_Ioo i.1 j.2 e
    exact h.increase v l t (fun q => k z ⟨t,q⟩ e) (r z e)
  have c : ContinuousOn (comparison u W f) (Icc a b) := by
    intro z e
    rcases e.1.eq_or_lt with rfl|g
    · exact (h.at_zero v i x).mono (Icc_subset_Icc i.1 j.2)
    rcases e.2.eq_or_lt with rfl|d
    · exact (h.at_zero v j y).mono (Icc_subset_Icc i.1 j.2)
    exact (w z ⟨g,d⟩).1.continuousAt.continuousWithinAt
  have m : StrictMonoOn (comparison u W f) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) c (by rw [interior_Icc]; exact fun z e => (w z e).2)
  have o := m (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p
  simp [comparison,x,y] at o

def ceiling (n : ℕ) := threshold (distance n)

theorem nodal (p : Resonant u n) : u.val.2.2<ceiling n := by
  obtain ⟨W,a,x,y,e,v,d,m⟩ := p
  change (Sturm.zeros 0 (extent u) W).Finite at d
  have h : Mode u W := ⟨a,x,y,e,v⟩
  obtain ⟨f,b⟩ := test u n
  by_contra! l
  let S := insert (0:ℝ) (insert (extent u) (Sturm.zeros 0 (extent u) f))
  have c : S.Finite := (b.fin.insert _).insert _
  have g : ∀ z ∈ S, z ∈ segment u ∧ f z=0 := by
    intro z i
    rcases i with q|q|q
    · rw [q]
      exact ⟨left_mem_Icc.mpr (pos u).le,b.left⟩
    · rw [q]
      exact ⟨right_mem_Icc.mpr (pos u).le,b.right⟩
    exact ⟨Ioo_subset_Icc_self q.1,q.2⟩
  have j : S.ncard ≤ (Sturm.zeros 0 (extent u) W).ncard+1 := by
    rw [Set.ncard_eq_toFinset_card _ c,Set.ncard_eq_toFinset_card _ d]
    apply Finset.card_le_of_interleaved
    intro z i t o p' r
    obtain ⟨u',g'⟩ := g z (c.mem_toFinset.mp i)
    obtain ⟨w,q⟩ := g t (c.mem_toFinset.mp o)
    obtain ⟨s',a',b'⟩ := h.between b l p' u' w g' q (by
      intro s' s₀ s₁
      have z' : s' ∈ Sturm.zeros 0 (extent u) f := ⟨Ioo_subset_Ioo u'.1 w.2 s₀,s₁⟩
      exact r s' (c.mem_toFinset.mpr (Or.inr (Or.inr z'))) s₀)
    exact ⟨s',d.mem_toFinset.mpr a',b'⟩
  unfold S at j
  rw [ncard_insert_of_notMem (by simp [Sturm.zeros,(pos u).ne]) (b.fin.insert _),
    ncard_insert_of_notMem (by simp [Sturm.zeros]) b.fin,b.card] at j
  change (Sturm.zeros 0 (extent u) W).ncard=n at m
  omega

theorem nonlinear_bound (h : nonlinear u) : u.val.2.2<ceiling (order u) := by
  rw [← index_live h]
  exact nodal (limit_obstruction (inside h)).1

theorem explicit (n : ℕ) :
    ceiling n=32/729/(1+1/(49*((n:ℝ)+1)^2*(n+2)^2))^3 := by
  unfold ceiling threshold distance waveNumber
  rw [div_pow,one_pow]
  ring_nf

#print axioms nodal
#print axioms nonlinear_bound
#print axioms explicit
end Barrier
end PC3461.Nodal
end
