import Comparison

/- Local comparison of the squared volume-coordinate gradients. Analyticity
is used only on the common open interval, continuity up to the two axes. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.LensInterval

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

structure Profile (A : ℝ → ℝ) : Prop where
  cont : ContinuousOn A I
  analytic : AnalyticOnNhd ℝ A J
  pos : ∀ x ∈ J, 0 < A x
  left : A (-1) = 0
  right : A 1 = 0

variable {A B : ℝ → ℝ} {u v z : ℝ}

private theorem Profile.reverse (h : Profile B) : Profile (fun x => B (-x)) := by
  have rev : MapsTo (fun x : ℝ => -x) J J :=
    fun _ hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨h.cont.comp (f := fun x => -x) continuous_neg.continuousOn ?_,
    fun x hx => (h.analytic _ (rev hx)).comp (f := fun y => -y) analyticAt_id.neg,
    fun x hx => h.pos _ (rev hx), by simp [h.right], h.left⟩
  exact fun _ hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem positive (hA : Profile A) (hB : Profile B) (hu : 0 < u)
    (hz : z ∈ J) (hy : u*z+v ∈ J)
    (e : ∀ᶠ x in 𝓝 z, B (u*x+v) = u^2*A x) :
    v = 0 ∧ u = 1 ∧ ∀ x ∈ I, B (u*x+v) = A x := by
  let a := (-1-v)/u
  let b := (1-v)/u
  let y := fun x => u*x+v
  have ea : y a = -1 := by dsimp [y, a]; field_simp; ring
  have eb : y b = 1 := by dsimp [y, b]; field_simp; ring
  have mono : StrictMono y := fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h hu) v
  have az : a < z := mono.lt_iff_lt.mp (ea.trans_lt hy.1)
  have zb : z < b := mono.lt_iff_lt.mp (hy.2.trans_eq eb.symm)
  let l := max (-1) a
  let r := min 1 b
  have lz : l < z := max_lt hz.1 az
  have zr : z < r := lt_min hz.2 zb
  have lr := lz.trans zr
  have domain : Ioo l r ⊆ J := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have target : MapsTo y (Ioo l r) J := by
    intro x hx
    exact ⟨ea.symm.trans_lt (mono ((le_max_right _ _).trans_lt hx.1)),
      (mono (hx.2.trans_le (min_le_right _ _))).trans_eq eb⟩
  have fy : AnalyticOnNhd ℝ (B ∘ y) (Ioo l r) := by
    intro x hx
    apply (hB.analytic _ (target hx)).comp
    exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have fa : AnalyticOnNhd ℝ (fun x => u^2*A x) (Ioo l r) :=
    fun x hx => analyticAt_const.mul (hA.analytic x (domain hx))
  have inner := fy.eqOn_of_preconnected_of_eventuallyEq fa isPreconnected_Ioo ⟨lz,zr⟩ e
  have closed : Icc l r ⊆ I := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have mapped : MapsTo y (Icc l r) I := by
    intro x hx
    exact ⟨ea.symm.trans_le (mono.monotone ((le_max_right _ _).trans hx.1)),
      (mono.monotone (hx.2.trans (min_le_right _ _))).trans_eq eb⟩
  have cy : Continuous y := by unfold y; fun_prop
  have whole : ∀ x ∈ Icc l r, B (y x) = u^2*A x :=
    fun _ hx => inner.of_subset_closure (hB.cont.comp cy.continuousOn mapped)
      (continuousOn_const.mul (hA.cont.mono closed)) Ioo_subset_Icc_self
      (by rw [closure_Ioo lr.ne]) hx
  have el := whole l (left_mem_Icc.mpr lr.le)
  have er := whole r (right_mem_Icc.mpr lr.le)
  have ae : a = -1 := by
    rcases lt_trichotomy a (-1) with h|h|h
    · rw [show l = -1 from max_eq_left h.le, hA.left, mul_zero] at el
      have m := hB.pos (y (-1)) ⟨ea.symm.trans_lt (mono h),
        (mono (hz.1.trans zb)).trans_eq eb⟩
      exact (m.ne' el).elim
    · exact h
    · rw [show l = a from max_eq_right h.le, ea, hB.left] at el
      have m := hA.pos a ⟨h, az.trans hz.2⟩
      exact ((mul_pos (sq_pos_of_pos hu) m).ne el).elim
  have be : b = 1 := by
    rcases lt_trichotomy b 1 with h|h|h
    · rw [show r = b from min_eq_right h.le, eb, hB.right] at er
      have m := hA.pos b ⟨hz.1.trans zb, h⟩
      exact ((mul_pos (sq_pos_of_pos hu) m).ne er).elim
    · exact h
    · rw [show r = 1 from min_eq_left h.le, hA.right, mul_zero] at er
      have m := hB.pos (y 1) ⟨ea.symm.trans_lt (mono (az.trans hz.2)),
        (mono h).trans_eq eb⟩
      exact (m.ne' er).elim
  rw [ae] at ea
  rw [be] at eb
  unfold y at ea eb
  have eu : u = 1 := by linarith
  refine ⟨by linarith,eu,?_⟩
  intro x hx
  have s := whole x (by simpa only [l, r, ae, be, max_self, min_self] using hx)
  simpa only [y, eu, one_pow, one_mul] using s

/-- A local affine comparison on a neighborhood of any one interior point
of the overlap extends to the entire normalized closed interval. -/
theorem rigidity (hA : Profile A) (hB : Profile B) (hu : u ≠ 0)
    (hz : z ∈ J) (hy : u*z+v ∈ J)
    (e : ∀ᶠ x in 𝓝 z, B (u*x+v) = u^2*A x) :
    v = 0 ∧ (u = 1 ∨ u = -1) ∧ ∀ x ∈ I, B (u*x+v) = A x := by
  rcases hu.lt_or_gt with hn|hp
  · have ht : -u*z + -v ∈ J := by constructor <;> linarith [hy.1, hy.2]
    have he : ∀ᶠ x in 𝓝 z, B (-(-u*x + -v)) = (-u)^2 * A x := by
      filter_upwards [e] with x hx
      rw [show -(-u*x + -v) = u*x+v by ring, neg_sq, hx]
    obtain ⟨hv,hs,hit⟩ := positive hA hB.reverse (neg_pos.mpr hn) hz ht he
    refine ⟨by linarith, Or.inr (by linarith), ?_⟩
    intro x hx
    have eq : B (-(-u*x + -v)) = A x := hit x hx
    rwa [show -(-u*x + -v) = u*x+v by ring] at eq
  · obtain ⟨hv,hs,hit⟩ := positive hA hB hp hz hy e
    exact ⟨hv, Or.inl hs, hit⟩

/-- Direct open-subinterval version. -/
theorem interval (hA : Profile A) (hB : Profile B) (hu : u ≠ 0)
    {l r : ℝ} (hlr : l < r) (sub : Ioo l r ⊆ J)
    (target : MapsTo (fun x => u*x+v) (Ioo l r) J)
    (eq : ∀ x ∈ Ioo l r, B (u*x+v) = u^2*A x) :
    v = 0 ∧ (u = 1 ∨ u = -1) ∧ ∀ x ∈ I, B (u*x+v) = A x := by
  obtain ⟨x,hx⟩ := exists_between hlr
  have mem : x ∈ Ioo l r := hx
  have near : ∀ᶠ y in 𝓝 x, y ∈ Ioo l r := isOpen_Ioo.mem_nhds mem
  exact rigidity hA hB hu (sub mem) (target mem) (near.mono (fun y hy => eq y hy))

/-- The same affine comparison carries the full warp profile, up to
a constant scale, even when this profile is not affine. -/
theorem warp (hA : Profile A) (hB : Profile B) (hu : u ≠ 0)
    (hz : z ∈ J) (hy : u*z+v ∈ J)
    (e : ∀ᶠ x in 𝓝 z, B (u*x+v) = u^2*A x)
    {G H : ℝ → ℝ} {c : ℝ} (cg : ContinuousOn G I) (ch : ContinuousOn H I)
    (ag : AnalyticOnNhd ℝ G J) (ah : AnalyticOnNhd ℝ H J)
    (eg : ∀ᶠ x in 𝓝 z, H (u*x+v) = c * G x) : ∀ x ∈ I, H (u*x+v) = c * G x := by
  obtain ⟨hv,hs,_⟩ := rigidity hA hB hu hz hy e
  let y := fun x => u*x+v
  have mi : MapsTo y J J := by
    intro x hx
    unfold y
    rcases hs with h|h <;> rw [hv,h] <;> constructor <;> linarith [hx.1,hx.2]
  have mc : MapsTo y I I := by
    intro x hx
    unfold y
    rcases hs with h|h <;> rw [hv,h] <;> constructor <;> linarith [hx.1,hx.2]
  have fy : AnalyticOnNhd ℝ (H ∘ y) J :=
    fun x hx => (ah _ (mi hx)).comp ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  have fg : AnalyticOnNhd ℝ (fun x => c * G x) J :=
    fun x hx => analyticAt_const.mul (ag x hx)
  have hit := fy.eqOn_of_preconnected_of_eventuallyEq fg isPreconnected_Ioo hz eg
  have cy : Continuous y := by unfold y; fun_prop
  exact fun _ hx => hit.of_subset_closure (ch.comp cy.continuousOn mc)
    (continuousOn_const.mul cg) Ioo_subset_Icc_self
    (by rw [closure_Ioo (show (-1 : ℝ) ≠ 1 by norm_num)]) hx

/-- For a normalized affine warp function, the local scale is fixed
and the slope changes sign precisely according to the interval map. -/
theorem affine_warp (hA : Profile A) (hB : Profile B) (hu : u ≠ 0)
    (hz : z ∈ J) (hy : u*z+v ∈ J)
    (e : ∀ᶠ x in 𝓝 z, B (u*x+v) = u^2*A x)
    {s t c : ℝ} (eg : ∀ᶠ x in 𝓝 z, 1 + t*(u*x+v) = c * (1 + s*x)) :
    c = 1 ∧ s = t*u ∧ ((u = 1 ∧ s = t) ∨ (u = -1 ∧ s = -t)) := by
  obtain ⟨hv,hs,_⟩ := rigidity hA hB hu hz hy e
  have all := warp hA hB hu hz hy e (G := fun x => 1+s*x) (H := fun x => 1+t*x)
    (c := c) (by fun_prop) (by fun_prop)
    (fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    (fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)) eg
  have hc : c = 1 := by simpa [hv, eq_comm] using all 0 (by constructor <;> norm_num)
  have he := all 1 (by constructor <;> norm_num)
  rw [hc, hv] at he
  have st : s = t*u := by linarith
  refine ⟨hc,st,?_⟩
  rcases hs with h|h
  · exact Or.inl ⟨h, by simpa [h] using st⟩
  · exact Or.inr ⟨h, by simpa [h] using st⟩

#print axioms rigidity
#print axioms interval
#print axioms warp
#print axioms affine_warp
end PC3461.LensInterval
end
