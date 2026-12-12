import GlobalPull

/- Normalization on [-1,1] from smooth ODE continuation. This is the
interval argument of LensInterval, using the flux ODE in place of the
analytic identity theorem. Both orders of the axes are allowed. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
variable {K B z u v c : ℝ} {G P Q H R S : ℝ → ℝ}

private theorem endpoints (h : Model K G P Q) (r : Model B H R S)
    {a b : ℝ} (hu : u ≠ 0) (hz : z ∈ J) (hy : line u v z ∈ J)
    (ea : S (line u v a) = 0) (eb : S (line u v b) = 0)
    (dom : ∀ x, line u v x ∈ J ↔ x ∈ Ioo a b)
    (g : ∀ᶠ x in 𝓝 z, H (line u v x) = G x)
    (p : ∀ᶠ x in 𝓝 z, R (line u v x) = P x)
    (q : ∀ᶠ x in 𝓝 z, S (line u v x) = u^2*Q x) :
    a = -1 ∧ b = 1 := by
  obtain ⟨az,zb⟩ := (dom z).mp hy
  let l := max (-1) a
  let t := min 1 b
  have lz : l < z := max_lt hz.1 az
  have zt : z < t := lt_min hz.2 zb
  have lt := lz.trans zt
  have src : Ioo l t ⊆ J := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have tgt : MapsTo (line u v) (Ioo l t) J := fun x hx =>
    (dom x).mpr ⟨(le_max_right _ _).trans_lt hx.1,hx.2.trans_le (min_le_right _ _)⟩
  have inner : EqOn (S ∘ line u v) (fun x => u^2*Q x) (Ioo l t) := by
    have all := (agreement h r hu isOpen_Ioo isPreconnected_Ioo src tgt ⟨lz,zt⟩ g p q).2
    exact fun x hx => (all x hx).2.2
  have closed : Icc l t ⊆ I := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have cy : Continuous (line u v) := by unfold line; fun_prop
  have mapped : MapsTo (line u v) (Icc l t) I := by
    have hp := tgt.closure cy
    rwa [closure_Ioo lt.ne,show closure J = I from closure_Ioo (by norm_num)] at hp
  have whole : ∀ x ∈ Icc l t, S (line u v x) = u^2*Q x :=
    fun _ hx => inner.of_subset_closure (r.cq.continuousOn.comp cy.continuousOn mapped)
      (continuousOn_const.mul (h.cq.continuousOn.mono closed)) Ioo_subset_Icc_self
      (by rw [closure_Ioo lt.ne]) hx
  have el := whole l (left_mem_Icc.mpr lt.le)
  have er := whole t (right_mem_Icc.mpr lt.le)
  constructor
  · rcases lt_trichotomy a (-1) with h'|h'|h'
    · rw [show l = -1 from max_eq_left h'.le, h.qa, mul_zero] at el
      exact ((r.pq _ ((dom _).mpr ⟨h',hz.1.trans zb⟩)).ne' el).elim
    · exact h'
    · rw [show l = a from max_eq_right h'.le, ea] at el
      exact ((mul_pos (sq_pos_of_ne_zero hu) (h.pq a ⟨h',az.trans hz.2⟩)).ne el).elim
  · rcases lt_trichotomy b 1 with h'|h'|h'
    · rw [show t = b from min_eq_right h'.le, eb] at er
      exact ((mul_pos (sq_pos_of_ne_zero hu) (h.pq b ⟨hz.1.trans zb,h'⟩)).ne er).elim
    · exact h'
    · rw [show t = 1 from min_eq_left h'.le, h.qb, mul_zero] at er
      exact ((r.pq _ ((dom _).mpr ⟨az.trans hz.2,h'⟩)).ne' er).elim

theorem normalize (h : Model K G P Q) (r : Model B H R S)
    (hu : u ≠ 0) (hz : z ∈ J) (hy : line u v z ∈ J)
    (g : ∀ᶠ x in 𝓝 z, H (line u v x) = G x)
    (p : ∀ᶠ x in 𝓝 z, R (line u v x) = P x)
    (q : ∀ᶠ x in 𝓝 z, S (line u v x) = u^2*Q x) :
    v = 0 ∧ u^2 = 1 := by
  let a := (-1-v)/u
  let b := (1-v)/u
  have ea : line u v a = -1 := by unfold line a; field_simp; ring
  have eb : line u v b = 1 := by unfold line b; field_simp; ring
  have sa := (congrArg S ea).trans r.qa
  have sb := (congrArg S eb).trans r.qb
  rcases hu.lt_or_gt with hn|hp
  · have mono : StrictAnti (line u v) :=
      fun _ _ hh => add_lt_add_left (mul_lt_mul_of_neg_left hh hn) v
    have dom (x) : line u v x ∈ J ↔ x ∈ Ioo b a := by
      change -1 < line u v x ∧ line u v x < 1 ↔ _
      rw [← ea,← eb,mono.lt_iff_gt,mono.lt_iff_gt,and_comm]
      rfl
    obtain ⟨ae,be⟩ := endpoints h r hu hz hy sb sa dom g p q
    rw [ae] at eb
    rw [be] at ea
    unfold line at ea eb
    exact ⟨by linarith, by rw [show u = -1 by linarith]; norm_num⟩
  · have mono : StrictMono (line u v) :=
      fun _ _ hh => add_lt_add_left (mul_lt_mul_of_pos_left hh hp) v
    have dom (x) : line u v x ∈ J ↔ x ∈ Ioo a b := by
      change -1 < line u v x ∧ line u v x < 1 ↔ _
      rw [← ea,← eb,mono.lt_iff_lt,mono.lt_iff_lt]
      rfl
    obtain ⟨ae,be⟩ := endpoints h r hu hz hy sa sb dom g p q
    rw [ae] at ea
    rw [be] at eb
    unfold line at ea eb
    exact ⟨by linarith, by rw [show u = 1 by linarith]; norm_num⟩

theorem closed_eq {F T : ℝ → ℝ} (cf : ContinuousOn F I) (ct : ContinuousOn T I)
    (eq : EqOn F T J) : EqOn F T I :=
  eq.of_subset_closure cf ct Ioo_subset_Icc_self
    (by rw [show closure J = I from closure_Ioo (by norm_num)])

theorem sign_maps (e : u^2 = 1) : MapsTo (fun x => u*x) J J := by
  intro x hx
  rcases sq_eq_one_iff.mp e with h|h <;> rw [h] <;> constructor <;> linarith [hx.1,hx.2]

def Same (u : ℝ) (G P Q H R S : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, H (u*x) = G x ∧ R (u*x) = P x ∧ S (u*x) = Q x

theorem rigidity (h : Model K G P Q) (r : Model B H R S)
    (hu : u ≠ 0) (hz : z ∈ J) (hy : line u v z ∈ J)
    (g : ∀ᶠ x in 𝓝 z, H (line u v x) = c*G x)
    (p : ∀ᶠ x in 𝓝 z, R (line u v x) = c^2*P x)
    (q : ∀ᶠ x in 𝓝 z, S (line u v x) = c*u^2*Q x) :
    c = 1 ∧ v = 0 ∧ u^2 = 1 ∧ K = B ∧ Same u G P Q H R S := by
  have hc := remove_scale h r hu hz hy g.self_of_nhds q
  subst c
  simp only [one_mul,one_pow] at g p q
  obtain ⟨e,sg⟩ := normalize h r hu hz hy g p q
  subst v
  have tar : MapsTo (line u 0) J J := by intro x hx; simpa [line] using sign_maps sg hx
  obtain ⟨kk,inner⟩ := agreement h r hu isOpen_Ioo isPreconnected_Ioo (Subset.rfl)
    tar hz g p q
  simp only [line,add_zero,sg,one_mul] at inner
  have cy : Continuous (fun x => u*x) := by fun_prop
  have map : MapsTo (fun x => u*x) I I := by
    have hp := (sign_maps sg).closure cy
    rwa [show closure J = I from closure_Ioo (by norm_num)] at hp
  refine ⟨rfl,rfl,sg,kk,fun x hx => ⟨?_,?_,?_⟩⟩
  · exact closed_eq (r.cg.continuousOn.comp cy.continuousOn map) h.cg.continuousOn
      (fun y hy => (inner y hy).1) hx
  · exact closed_eq (r.cp.continuousOn.comp cy.continuousOn map) h.cp.continuousOn
      (fun y hy => (inner y hy).2.1) hx
  · exact closed_eq (r.cq.continuousOn.comp cy.continuousOn map) h.cq.continuousOn
      (fun y hy => (inner y hy).2.2) hx

#print axioms normalize
#print axioms rigidity
end PC3461.Global
end
