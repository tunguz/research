import SturmPotential

/- Strict Sturm ordering. Increasing absolute tilt strictly raises
the matching b of a fixed order. At fixed tilt the matching values
of b are strictly decreasing with order. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def Resonance (b t : ℝ) (n : ℕ) := Region b t ∧
  ∃ u : Root, u.val=param b t 0 ∧ Nodal.Resonant u n

variable {b c t u r s x : ℝ} {m n : ℕ} {f j : ℝ → ℝ}

theorem plus_pos (r₀ : 0≤r) (p : r<1) (i : x ∈ Global.J) : 0<plus r x :=
  div_pos (by linarith) (divisor_pos p i)

theorem plus_lt (l : r<s) (p : s<1) (i : x ∈ Global.J) : plus r x<plus s x := by
  rw [plus,plus,div_lt_div_iff₀ (divisor_pos (l.trans p) i) (divisor_pos p i)]
  unfold divisor
  linarith [mul_pos (mul_pos (sub_pos.mpr l) (sub_pos.mpr (interior_sq i)))
    (show 0<1+x^2 by positivity)]

theorem minus_le (l : r ≤ s) (p : s<1) (i : x ∈ Global.J) : minus s x ≤ minus r x := by
  rw [minus,minus,div_le_div_iff₀ (divisor_pos p i) (divisor_pos (l.trans_lt p) i)]
  unfold divisor
  linarith [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (1-x^2))]

theorem shift_pos (r₀ : 0≤r) (p : r<1) (w : Dirichlet (potential b r) f j) :
    0<shift b := by
  by_contra! h
  let g := fun x : ℝ => 2-x^2
  have a (x : ℝ) (i : x ∈ Global.J) : 0<g x := by unfold g; linarith [interior_sq i]
  have v : Equation (fun x => 2/g x) g (fun x => -2*x) := by
    refine ⟨by unfold g; fun_prop,by fun_prop,?_,?_⟩
    · intro x _
      exact (((hasDerivAt_id' x).fun_pow 2).const_sub 2).congr_deriv (by ring)
    intro x i
    exact ((hasDerivAt_id' x).const_mul (-2)).congr_deriv (by field_simp [(a x i).ne'])
  have e : nodes g=∅ := eq_empty_iff_forall_notMem.mpr fun x i => (a x i.1).ne' i.2
  have l : ∀ x ∈ Global.J, potential b r x<2/g x := by
    intro x i
    exact lt_of_le_of_lt (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg h
      (plus_pos r₀ p i).le).trans (by positivity))) (div_pos (by norm_num) (a x i))
  have k := w.compare v l (by rw [e]; exact finite_empty)
  simp [e] at k

theorem potential_lt (p : 0<shift b) (d : 0<c) (q : c≤b) (k : 0≤r)
    (l : r ≤ s) (o : s<1) (h : c<b ∨ r<s) (i : x ∈ Global.J) :
    potential b r x < potential c s x := by
  have t' : shift b ≤ shift c := by
    unfold shift
    gcongr

  have z := plus_pos (k.trans l) o i
  have a : shift b*plus r x<shift c*plus s x := by
    rcases h with h|h
    · have strict : shift b < shift c := by unfold shift; gcongr
      apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right strict z)
      apply mul_le_mul_of_nonneg_left _ p.le
      rcases l.eq_or_lt with rfl|j'
      · exact le_rfl
      exact (plus_lt j' o i).le
    exact (mul_lt_mul_of_pos_left (plus_lt h o i) p).trans_le
      (mul_le_mul_of_nonneg_right t' z.le)
  have v : 0 < minus s x := div_pos (sub_pos.mpr o) (divisor_pos o i)
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le (minus_le l o i) 2)
    (show 0≤8*x^2 by positivity)
  unfold potential
  linarith

theorem Resonance.compare (a : Resonance b t n) (v : Resonance c u m)
    (q : c≤b) (l : |t| ≤ |u|) (h : c<b ∨ |t| < |u|) : n < m := by
  obtain ⟨p,w,e,z⟩ := a
  obtain ⟨j,y,f',k⟩ := v
  obtain ⟨d,g⟩ := choice p.small
  obtain ⟨e',s'⟩ := choice j.small
  obtain ⟨_,_,A,i⟩ := symmetrize p e z g
  obtain ⟨_,_,B,o⟩ := symmetrize j f' k s'
  have t₀ := shift_pos (sq_nonneg d) g.sq A
  have r : d^2≤e'^2 := le_of_not_gt (fun w => l.not_gt ((s'.square_lt g).mp w))
  rw [← i,← o]
  exact A.compare B.toEquation
    (fun _ t' => potential_lt t₀ j.pos q (sq_nonneg d) r s'.sq
      (h.imp_right (g.square_lt s').mpr) t') B.fin

theorem Resonance.strict (a : Resonance b t n) (v : Resonance c u n) (l : |t| < |u|) :
    b<c := lt_of_not_ge fun q => (lt_irrefl n) (a.compare v q l.le (Or.inr l))

theorem Resonance.mono (a : Resonance b t n) (v : Resonance c u n) (l : |t| ≤ |u|) :
    b≤c := le_of_not_gt fun q => (lt_irrefl n) (a.compare v q.le l (Or.inl q))

theorem Resonance.single (a : Resonance b t n) (v : Resonance c u n) (l : |t| = |u|) :
    b=c := le_antisymm (a.mono v l.le) (v.mono a l.ge)

theorem Resonance.ordered (a : Resonance b t n) (v : Resonance c t m) (l : n < m) :
    c<b := by
  by_contra! h
  rcases h.eq_or_lt with rfl|e
  · obtain ⟨p,w,i,z⟩ := a
    obtain ⟨_,y,d,k⟩ := v
    have q : w=y := Subtype.ext (i.trans d.symm)
    subst y
    exact l.ne (p.unique i z k)
  exact (v.compare a h le_rfl (Or.inl e)).not_ge l.le

theorem homogeneous (n : ℕ) : Resonance (1-3*Sturm.mass n) 0 n :=
  ⟨(seed_coords n).1,_,(seed_coords n).2,Sturm.homogeneous n⟩

theorem Resonance.bound (a : Resonance b t n) : 1-3*Sturm.mass n≤b :=
  (homogeneous n).mono a (by simp [abs_nonneg])

#print axioms Resonance.strict
#print axioms Resonance.single
#print axioms Resonance.ordered
#print axioms Resonance.bound
end PC3461.Bifurcation
end
