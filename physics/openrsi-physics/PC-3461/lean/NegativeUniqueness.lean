import NegativeGronwall
import NegativeFlux
import NegativeEstimates
import NegativeLipschitz

/- Uniqueness from the singular axis in the smooth class, without any
analyticity or assumption of common length. -/
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Negative
open NegativeFlux

private theorem cancel_weight {δ w Q q U u V v X Y M B L A : ℝ}
    (hd : 0 < δ) (hw : 0 < w) (hq : δ*w ≤ Q)
    (hU : 0 < U) (hu : 0 < u) (hB : |U| ≤ B) (hb : |v| ≤ B)
    (hx : X = Q * (V/U)) (hy : Y = q * (v/u))
    (he : |U-u| ≤ M) (hf : |X-Y| ≤ L*M*w) (hg : |Y| ≤ B*w)
    (hr : |Q-q| ≤ A*M*w) :
    |V-v| ≤ ((B*L+B+A*B)/δ)*M := by
  have key : Q*(V-v) = U*(X-Y) + (U-u)*Y - (Q-q)*v := by
    rw [hx, hy]
    field_simp
    ring
  have hQ := (mul_pos hd hw).trans_le hq
  apply le_of_mul_le_mul_left _ (mul_pos hd hw)
  calc
    δ*w * |V-v| ≤ Q * |V-v| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ = |U*(X-Y) + (U-u)*Y - (Q-q)*v| := by rw [← key, abs_mul, abs_of_pos hQ]
    _ ≤ |U*(X-Y)| + |(U-u)*Y| + |(Q-q)*v| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ B*(L*M*w) + M*(B*w) + (A*M*w)*B := by
      simp only [abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul hB hf (abs_nonneg _) ((abs_nonneg _).trans hB))
        (mul_le_mul he hg (abs_nonneg _) ((abs_nonneg _).trans he)))
        (mul_le_mul hr hb (abs_nonneg _) ((abs_nonneg _).trans hr))
    _ = δ*w*(((B*L+B+A*B)/δ)*M) := by field_simp

variable {a b d t Λ c K : ℝ} {G P Q g p q : ℝ → ℝ}

private theorem component {U u H J : ℝ → ℝ} {L : ℝ}
    (h : System Λ c K a b G P Q) (h' : System Λ c K a d g p q)
    (hs : derivWithin Q (Icc a b) a = derivWithin q (Icc a d) a)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a d) (hL : 0 < L)
    (cu : ContDiffOn ℝ ∞ U (Icc a b)) (cu' : ContDiffOn ℝ ∞ u (Icc a d))
    (pu : ∀ x ∈ Icc a b, 0 < U x) (pu' : ∀ x ∈ Icc a d, 0 < u x)
    (df : ∀ x ∈ Ioo a b, HasDerivAt (flux Q U) (H x) x)
    (df' : ∀ x ∈ Ioo a d, HasDerivAt (flux q u) (J x) x)
    (cj : ContinuousOn J (Icc a d))
    (hlip : ∀ x ∈ Icc a t, |H x-J x| ≤ L*(|G x-g x| + |P x-p x|))
    (hle : ∀ x, |U x-u x| ≤ |G x-g x| + |P x-p x|) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioo a t, ∀ M : ℝ,
      (∀ y ∈ Icc a x, |G y-g y| + |P y-p y| ≤ M) →
      ∀ s ∈ Icc a x, |U x-u x| ≤ |U s-u s| + C*M*(x-s) := by
  have sub := Icc_subset_Icc (le_refl a) ht.2.le
  have sub' := Icc_subset_Icc (le_refl a) ht'.2.le
  have cd := (cu'.derivWithin (uniqueDiffOn_Icc h'.ordered) (m := ∞) (by simp)).continuousOn
  let R := fun y => |U y| + |derivWithin u (Icc a d) y| + |J y| + 1
  have cr : ContinuousOn R (Icc a t) :=
    ((((cu.continuousOn.mono sub).abs.add (cd.mono sub').abs).add (cj.mono sub').abs).add
      continuousOn_const)
  obtain ⟨w, _, hw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1.le) cr
  let B := R w
  have hB : 0 < B := by unfold B R; positivity
  have bounds : ∀ y ∈ Ioo a t, |U y| ≤ B ∧ |deriv u y| ≤ B ∧ |J y| ≤ B := by
    intro y hy
    have hi : R y ≤ B := hw (Ioo_subset_Icc_self hy)
    unfold R at hi
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 (hy.2.trans ht'.2))] at hi
    constructor
    · linarith [abs_nonneg (deriv u y), abs_nonneg (J y)]
    constructor
    · linarith [abs_nonneg (U y), abs_nonneg (J y)]
    · linarith [abs_nonneg (U y), abs_nonneg (deriv u y)]
  obtain ⟨δ, hd, hq⟩ := NegativeGronwall.lower h.ordered ht h.cq h.qa h.la h.pq
  let A := 6 * |Λ| * (b-a)
  have hab := h.ordered
  have hA : 0 ≤ A := by unfold A; positivity
  let C := (B*L+B+A*B)/δ
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro x hx M hM s hsx
  rcases hsx.2.eq_or_lt with eq|lt
  · subst s; simp
  have cont : ContinuousOn (fun y => U y-u y) (Icc s x) :=
    ((cu.continuousOn.mono sub).sub (cu'.continuousOn.mono sub')).mono
      (Icc_subset_Icc hsx.1 hx.2.le)
  have estimate : |(U x-u x)-(U s-u s)| ≤ C*M*(x-s) := by
    apply NegativeEstimates.slope_bound lt cont
    intro y hy
    have yx : y ∈ Ioo a x := ⟨hsx.1.trans_lt hy.1, hy.2⟩
    have yt : y ∈ Ioo a t := ⟨yx.1, hy.2.trans hx.2⟩
    have yb : y ∈ Ioo a b := ⟨yt.1, yt.2.trans ht.2⟩
    have yd : y ∈ Ioo a d := ⟨yt.1, yt.2.trans ht'.2⟩
    refine ⟨deriv U y - deriv u y,
      (PositiveReduction.dif cu yb).sub (PositiveReduction.dif cu' yd), ?_⟩
    have he := (hle y).trans (hM y (Ioo_subset_Icc_self yx))
    have hf := NegativeFlux.delta (M := L*M) yb yd h.cq cu h'.cq cu' h.qa h'.qa
      pu pu' df df' (fun z hz => (hlip z ⟨hz.1.le, (hz.2.trans yt.2).le⟩).trans
        (mul_le_mul_of_nonneg_left (hM z ⟨hz.1.le, (hz.2.trans hy.2).le⟩) hL.le))
    have hg := NegativeFlux.bound (M := B) yd h'.cq cu' h'.qa pu' df'
      (fun z hz => (bounds z ⟨hz.1, hz.2.trans yt.2⟩).2.2)
    have hr := NegativeEstimates.delta h h' hs yb yd M ((abs_nonneg _).trans he)
      (fun z hz => (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hM z ⟨hz.1, hz.2.trans hy.2.le⟩))
    exact cancel_weight hd (sub_pos.mpr yt.1) (hq y yt)
      (pu y (Ioo_subset_Icc_self yb)) (pu' y (Ioo_subset_Icc_self yd))
      (bounds y yt).1 (bounds y yt).2.1 rfl rfl he hf hg hr
  calc
    _ = |U s-u s + ((U x-u x)-(U s-u s))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl estimate)

private theorem interior_eq (h : System Λ c K a b G P Q) (h' : System Λ c K a d g p q)
    (hs : derivWithin Q (Icc a b) a = derivWithin q (Icc a d) a)
    (hg : G a = g a) (hp : P a = p a) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a d) :
    G t = g t ∧ P t = p t ∧ Q t = q t := by
  have sub := Icc_subset_Icc (le_refl a) ht.2.le
  have sub' := Icc_subset_Icc (le_refl a) ht'.2.le
  have Gc := h.cg.continuousOn.mono sub
  have Pc := h.cp.continuousOn.mono sub
  have gc := h'.cg.continuousOn
  have pc := h'.cp.continuousOn
  obtain ⟨L, hL, hlip⟩ := NegativeLipschitz.bound Λ c K Gc Pc (gc.mono sub') (pc.mono sub')
    (fun y hy => h.pg y (sub hy)) (fun y hy => h.pp y (sub hy))
    (fun y hy => h'.pg y (sub' hy)) (fun y hy => h'.pp y (sub' hy))
  have c₀ := pc.div gc (fun x hx => (h'.pg x hx).ne')
  have c₁ : ContinuousOn (fun x => p x/g x - 2*c - 2*Λ*g x) (Icc a d) :=
    (c₀.sub continuousOn_const).sub (continuousOn_const.mul gc)
  have c₂ : ContinuousOn (fun x => K/(g x*p x^2) - p x/g x - 2*Λ*g x) (Icc a d) :=
    ((continuousOn_const.div (gc.mul (pc.pow 2)) (fun x hx =>
      mul_ne_zero (h'.pg x hx).ne' (pow_ne_zero 2 (h'.pp x hx).ne'))).sub c₀).sub
      (continuousOn_const.mul gc)
  obtain ⟨A, ha, e₁⟩ := component
    (H := fun x => P x/G x - 2*c - 2*Λ*G x) h h' hs ht ht' hL
    h.cg h'.cg h.pg h'.pg h.u h'.u c₁ (fun y hy => (hlip y hy).1)
    (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨B, hb, e₂⟩ := component
    (H := fun x => K/(G x*P x^2) - P x/G x - 2*Λ*G x) h h' hs ht ht' hL
    h.cp h'.cp h.pp h'.pp h.v h'.v c₂ (fun y hy => (hlip y hy).2)
    (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  let f := fun x => |G x-g x| + |P x-p x|
  have cf : ContinuousOn f (Icc a t) :=
    (Gc.sub (gc.mono sub')).abs.add (Pc.sub (pc.mono sub')).abs
  have hz : ∀ x ∈ Icc a t, f x = 0 := by
    apply NegativeGronwall.vanish ht.1 (add_pos ha hb) cf
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by simp [f, hg, hp])
    intro x hx M hM s hS
    unfold f
    linarith [e₁ x hx M hM s hS, e₂ x hx M hM s hS]
  have ze (x : ℝ) (hx : x ∈ Icc a t) : |G x-g x| ≤ 0 :=
    (le_add_of_nonneg_right (abs_nonneg (P x-p x))).trans (hz x hx).le
  have rt := right_mem_Icc.mpr ht.1.le
  have hq := NegativeEstimates.delta h h' hs ht ht' 0 le_rfl ze
  have z := hz t rt
  unfold f at z
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (ze t rt)),
    sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (G t-g t)] : |P t-p t| ≤ 0)),
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hq : |Q t-q t| ≤ 0))⟩

/-- At fixed constants and first-axis coordinate scale, the two positive
axis values determine the entire smooth solution and its other endpoint. -/
theorem unique (h : System Λ c K a b G P Q) (h' : System Λ c K a d g p q)
    (hs : derivWithin Q (Icc a b) a = derivWithin q (Icc a d) a)
    (hg : G a = g a) (hp : P a = p a) :
    b = d ∧ EqOn G g (Icc a b) ∧ EqOn P p (Icc a b) ∧ EqOn Q q (Icc a b) := by
  have hm := lt_min h.ordered h'.ordered
  have left := Icc_subset_Icc (le_refl a) (min_le_left b d)
  have right := Icc_subset_Icc (le_refl a) (min_le_right b d)
  have eq (x : ℝ) (hx : x ∈ Ioo a (min b d)) :=
    interior_eq h h' hs hg hp ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
      ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have ext : Icc a (min b d) ⊆ closure (Ioo a (min b d)) := by rw [closure_Ioo hm.ne]
  have eqQ : EqOn Q q (Ioo a (min b d)) := fun x hx => (eq x hx).2.2
  have eQ := eqQ.of_subset_closure (h.cq.continuousOn.mono left)
    (h'.cq.continuousOn.mono right) Ioo_subset_Icc_self ext
  have e := eQ (right_mem_Icc.mpr hm.le)
  have bd : b = d := by
    rcases lt_trichotomy b d with l|m|r
    · rw [min_eq_left l.le, h.qb] at e
      exact False.elim ((h'.pq b ⟨h.ordered, l⟩).ne e)
    · exact m
    · rw [min_eq_right r.le, h'.qb] at e
      exact False.elim ((h.pq d ⟨h'.ordered, r⟩).ne' e)
  have eqG : EqOn G g (Ioo a (min b d)) := fun x hx => (eq x hx).1
  have eqP : EqOn P p (Ioo a (min b d)) := fun x hx => (eq x hx).2.1
  have eG := eqG.of_subset_closure (h.cg.continuousOn.mono left)
    (h'.cg.continuousOn.mono right) Ioo_subset_Icc_self ext
  have eP := eqP.of_subset_closure (h.cp.continuousOn.mono left)
    (h'.cp.continuousOn.mono right) Ioo_subset_Icc_self ext
  rw [min_eq_left bd.le] at eG eP eQ
  exact ⟨bd, eG, eP, eQ⟩

#print axioms unique
end PC3461.Negative
end
