import OrderAll

/- Between consecutive zeros of a function there is a zero of its
derivative. Applying this twice to a weighted derivative vanishing
at the two endpoints gives the exact zero count after differentiation. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Sturm

def zeros (a b : ℝ) (f : ℝ → ℝ) := {x ∈ Ioo a b | f x=0}

variable {a b : ℝ} {f g : ℝ → ℝ}

theorem interleaving {s t : Set ℝ} (ht : t.Finite)
    (h : ∀ x ∈ s, ∀ y ∈ s, x<y → ∃ z ∈ t, x<z ∧ z<y) :
    s.Finite ∧ s.ncard ≤ t.ncard+1 := by
  have k (u : Set ℝ) (m : u ⊆ s) (fu : u.Finite) : u.ncard ≤ t.ncard+1 := by
    rw [Set.ncard_eq_toFinset_card _ fu,Set.ncard_eq_toFinset_card _ ht]
    refine Finset.card_le_of_interleaved ?_
    intro x hx y hy j _
    obtain ⟨z,p,l⟩ := h x (m (fu.mem_toFinset.mp hx)) y (m (fu.mem_toFinset.mp hy)) j
    exact ⟨z,ht.mem_toFinset.mpr p,l⟩
  rcases s.finite_or_infinite with fs|ns
  · exact ⟨fs,k _ Subset.rfl fs⟩
  obtain ⟨u,m,fu,e⟩ := ns.exists_subset_ncard_eq (t.ncard+2)
  have w := k u m fu
  omega

theorem between (c : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (e : f x=f y) (l : x<y) :
    ∃ z ∈ zeros a b g, x<z ∧ z<y := by
  have j : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨z,m,w⟩ := exists_hasDerivAt_eq_zero l (c.mono (Icc_subset_Icc hx.1 hy.2)) e
    (fun t ht => d t (j ht))
  exact ⟨z,⟨j m,w⟩,m⟩

theorem count_derivative (c : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (fg : (zeros a b g).Finite) :
    (zeros a b f).Finite ∧ (zeros a b f).ncard ≤ (zeros a b g).ncard+1 :=
  interleaving fg (fun _ h _ k => between c d (Ioo_subset_Icc_self h.1)
    (Ioo_subset_Icc_self k.1) (h.2.trans k.2.symm))

theorem count_ends (ab : a<b) (c : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (fg : (zeros a b g).Finite)
    (l : f a=0) (r : f b=0) :
    (zeros a b f).Finite ∧ (zeros a b f).ncard+1 ≤ (zeros a b g).ncard := by
  have m : ∀ x ∈ insert a (insert b (zeros a b f)), x ∈ Icc a b ∧ f x=0 := by
    intro x hx
    rcases hx with e|e|e
    · exact e.symm ▸ (show a ∈ Icc a b ∧ f a=0 from ⟨left_mem_Icc.mpr ab.le,l⟩)
    · exact e.symm ▸ (show b ∈ Icc a b ∧ f b=0 from ⟨right_mem_Icc.mpr ab.le,r⟩)
    exact ⟨Ioo_subset_Icc_self e.1,e.2⟩
  have j := (interleaving (s:=insert a (insert b (zeros a b f))) fg
    (fun _ h _ k => between c d (m _ h).1 (m _ k).1 ((m _ h).2.trans (m _ k).2.symm))).2
  have t := (count_derivative c d fg).1
  rw [ncard_insert_of_notMem (by simp [ab.ne,zeros]) (t.insert _),
      ncard_insert_of_notMem (by simp [zeros]) t] at j
  exact ⟨t,Nat.le_of_succ_le_succ j⟩

#print axioms interleaving
#print axioms count_derivative
#print axioms count_ends
end PC3461.Sturm
end
