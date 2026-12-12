import SturmJacobi

/- Exact quantization by Rolle interlacing. No completeness theorem
for a family of orthogonal polynomials is needed. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Sturm

variable {a b β μ : ℝ} {q f : ℝ → ℝ} {k n : ℕ}

theorem flux_zeros (v : Quadratic a b β q) :
    zeros a b (flux a b q k f)=zeros a b (D a b f) := by
  ext x
  by_cases i : x ∈ Ioo a b
  · simp only [zeros,mem_ofPred_eq,i,flux,mul_eq_zero,pow_ne_zero (k+1) (v.pos _ i).ne',false_or]
  exact iff_of_false (fun h => i h.1) (fun h => i h.1)

theorem rhs_zeros (v : Quadratic a b β q) (h : μ≠0) :
    zeros a b (rhs q k μ f)=zeros a b f := by
  ext x
  by_cases i : x ∈ Ioo a b
  · simp only [zeros,mem_ofPred_eq,i,rhs,mul_eq_zero,pow_ne_zero k (v.pos _ i).ne',h,false_or]
  exact iff_of_false (fun z => i z.1) (fun z => i z.1)

theorem Wave.flux_cont (w : Wave a b q k μ f) (v : Quadratic a b β q) :
    ContinuousOn (flux a b q k f) (Icc a b) :=
  (v.smooth.continuousOn.pow (k+1)).mul (smooth_D v.ord w.smooth).continuousOn

theorem Wave.drop (w : Wave a b q k μ f) (v : Quadratic a b β q) (h : μ≠0)
    (c : (zeros a b f).Finite) :
    (zeros a b (D a b f)).Finite ∧ (zeros a b (D a b f)).ncard+1=(zeros a b f).ncard := by
  have j := (flux_eq v w.smooth).mp w
  have e := count_ends v.ord (w.flux_cont v) j (by rw [rhs_zeros v h]; exact c)
    (by simp [flux,v.left]) (by simp [flux,v.right])
  rw [flux_zeros v,rhs_zeros v h] at e
  have t := count_derivative w.smooth.continuousOn (fun _ i => diff w.smooth i) e.1
  exact ⟨e.1,le_antisymm e.2 t.2⟩

theorem Wave.constant (w : Wave a b q k μ f) (v : Quadratic a b β q) (h : μ=0) :
    ∀ x ∈ Icc a b, f x=f a := by
  have j := (flux_eq v w.smooth).mp w
  have z (x : ℝ) (i : x ∈ Ioo a b) : D a b f x=0 := by
    have sub := Icc_subset_Icc (a₁:=a) le_rfl i.2.le
    obtain ⟨t,m,y⟩ := exists_hasDerivAt_eq_slope _ _ i.1 ((w.flux_cont v).mono sub)
      (fun t ht => j t ⟨ht.1,ht.2.trans i.2⟩)
    have p := ((eq_div_iff (sub_ne_zero.mpr i.1.ne')).mp y).symm
    simp only [rhs,h,flux,v.left,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero] at p
    exact (mul_eq_zero.mp p).resolve_left (pow_ne_zero _ (v.pos _ i).ne')
  intro x i
  rcases i.1.eq_or_lt with rfl|l
  · rfl
  obtain ⟨t,m,y⟩ := exists_hasDerivAt_eq_slope _ (D a b f) l
    (w.smooth.continuousOn.mono (Icc_subset_Icc le_rfl i.2))
    (fun t ht => diff w.smooth ⟨ht.1,ht.2.trans_le i.2⟩)
  have p := ((eq_div_iff (sub_ne_zero.mpr l.ne')).mp y).symm
  rw [z t ⟨m.1,m.2.trans_le i.2⟩,zero_mul] at p
  exact sub_eq_zero.mp p

theorem Wave.spectrum (w : Wave a b q k μ f) (v : Quadratic a b β q)
    (c : (zeros a b f).Finite) (z : (zeros a b f).ncard=n) :
    μ= -β*n*((n:ℝ)+2*k+1) := by
  induction n generalizing k μ f with
  | zero =>
    have m : μ=0 := by
      by_contra h
      have e := (w.drop v h c).2
      omega
    simp [m]
  | succ n ih =>
    have h : μ≠0 := by
      intro e
      have t := nonempty_iff_ne_empty.mpr (mt (ncard_eq_zero c).mpr
        (z.trans_ne (Nat.succ_ne_zero _)))
      obtain ⟨x,i⟩ := t
      have j := w.constant v e
      apply (Set.Ioo_infinite v.ord)
      exact c.subset (fun y m => ⟨m,(j y (Ioo_subset_Icc_self m)).trans
        ((j x (Ioo_subset_Icc_self i.1)).symm.trans i.2)⟩)
    obtain ⟨p,r⟩ := w.drop v h c
    have l := ih (w.next v) p (Nat.add_right_cancel (r.trans z))
    push_cast at l ⊢
    linear_combination l

#print axioms Wave.drop
#print axioms Wave.spectrum
end PC3461.Sturm
end
