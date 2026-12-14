import FullProjectionSection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Compact middle-band argument of FULL_PROJECTION.md §3. A point is
(K, (log g, log P)). Only limits of the actual matching sets S n require
a nonzero directional test. All matching estimates are hypotheses. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Band

abbrev Point := ℝ × Plane

/-- Differentiate in the two log jets with K fixed. -/
def grad (F : Point → ℝ) (x : Point) : Plane →L[ℝ] ℝ :=
  fderiv ℝ (fun q => F (x.1,q)) x.2

def coords (q : Plane) : Plane := (2 * q.1 + q.2, (-2⁻¹) * q.2)

/-- The comparison test can vary by a differentiable unit. For a
nonconstant shot take t = h'_aff + c. At the constant shot take t = 0. -/
def Tested (Φ : Point → ℝ) (x : Point) : Prop :=
  ∃ (L : Plane → ℝ) (u : Plane → ℝ) (t : ℝ),
    DifferentiableAt ℝ L (coords x.2) ∧ L (coords x.2) = 0 ∧
    DifferentiableAt ℝ u x.2 ∧ u x.2 ≠ 0 ∧
    (∀ᶠ q in 𝓝 x.2, Φ (x.1,q) = u q * L (coords q)) ∧
    let D := fderiv ℝ L (coords x.2)
    D (1,0) + t * D (0,1) ≠ 0

variable {Φ : Point → ℝ} {x : Point}

theorem tested_grad (test : Tested Φ x) : grad Φ x ≠ 0 := by
  obtain ⟨L,u,t,hL,hz,hu,hn,he,ht⟩ := test
  let v : Plane := ((1 + 2*t)/2, -2*t)
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := x.2)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := x.2)
  have hd := ((h₁.const_mul 2).add h₂).prodMk (h₂.const_mul (-2⁻¹))
  have hv : fderiv ℝ coords x.2 v = (1,t) := by
    rw [show fderiv ℝ coords x.2 = _ from hd.fderiv]
    ext <;> simp [v]
    ring
  have dl := hL.hasFDerivAt.comp x.2 (hd.differentiableAt.hasFDerivAt)
  have eq : grad Φ x = _ := ((hu.hasFDerivAt.mul dl).congr_of_eventuallyEq he).fderiv
  intro h
  have h0 : grad Φ x v = 0 := by rw [h]; rfl
  rw [eq] at h0
  change u x.2 * fderiv ℝ L (coords x.2) (fderiv ℝ coords x.2 v) +
      L (coords x.2) * fderiv ℝ u x.2 v = 0 at h0
  rw [hv,hz,zero_mul,add_zero] at h0
  have hD := (mul_eq_zero.mp h0).resolve_left hn
  apply ht
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  simpa using hD

/-- At an order n, S n only records the candidates in extreme charts.
Taking a closure after each order cutoff allows their angular constants
to drift. -/
def tail (S : ℕ → Set Point) (n : ℕ) :=
  closure (⋃ k ≥ n, S k)

def gap (F : Point → ℝ) (x : Point) := |F x| + ‖grad F x‖

variable {S : ℕ → Set Point} {C : Set Point}

theorem eventualMargin (compact : IsCompact C)
    (contains : ∀ n, S n ⊆ C)
    (cp : ContinuousOn Φ C) (cg : ContinuousOn (grad Φ) C)
    (lim : ∀ x ∈ C, (∀ n, x ∈ tail S n) → Φ x = 0 → Tested Φ x) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ x ∈ S n, δ ≤ gap Φ x := by
  have cont : ContinuousOn (gap Φ) C := cp.abs.add cg.norm
  let Z := C ∩ gap Φ ⁻¹' Iic 0
  have hZ : IsCompact Z :=
    compact.of_isClosed_subset (cont.preimage_isClosed_of_isClosed compact.isClosed
      isClosed_Iic) inter_subset_left
  have cover : Z ⊆ ⋃ n, (tail S n)ᶜ := by
    rintro p ⟨hp,hg⟩
    by_contra he
    have hm : ∀ n, p ∈ tail S n := by
      intro n
      by_contra hn
      exact he (mem_iUnion.mpr ⟨n,hn⟩)
    change |Φ p| + ‖grad Φ p‖ ≤ 0 at hg
    have zero : Φ p = 0 := abs_nonpos_iff.mp
      (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hg)
    have hn := norm_pos_iff.mpr (tested_grad (lim p hp hm zero))
    exact (not_lt_of_ge hg) (add_pos_of_nonneg_of_pos (abs_nonneg _) hn)
  have mono : Monotone (fun n => (tail S n)ᶜ) := by
    intro i j hij
    apply compl_subset_compl.mpr
    apply closure_mono
    exact iUnion₂_mono' fun k hk => ⟨k,le_trans hij hk,Subset.rfl⟩
  obtain ⟨N,hN⟩ := hZ.elim_directed_cover _ (fun _ => isClosed_closure.isOpen_compl)
    cover mono.directed_le
  have ht : IsCompact (C ∩ tail S N) := compact.inter_right isClosed_closure
  have hp : ∀ p ∈ C ∩ tail S N, 0 < gap Φ p := by
    rintro p ⟨hc,ht'⟩
    exact lt_of_not_ge fun h => hN ⟨hc,h⟩ ht'
  obtain ⟨δ,hδ,hb⟩ := ht.exists_forall_le' (cont.mono inter_subset_left) hp
  exact ⟨N,δ,hδ,fun n hn p h => hb p ⟨contains n h,subset_closure (mem_iUnion₂.mpr ⟨n,hn,h⟩)⟩⟩

/-- Given a positive lower bound on the gap and a uniform C¹ error
coefficient, this is an inclusive sufficient cutoff in order. -/
def cutoff (d M δ : ℝ) : ℕ := ⌊Real.log (M / δ) / d⌋₊

variable {d M δ : ℝ} {n : ℕ}

theorem cutoffBound (hd : 0 < d) (hM : 0 < M) (hδ : 0 < δ)
    (hn : cutoff d M δ ≤ n) {r : ℝ} (hr : d ≤ r) :
    Real.exp (-(((n : ℝ) + 1)*r)) * M < δ := by
  have h : Real.log (M / δ) / d < (n : ℝ) + 1 :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (add_le_add_left (Nat.cast_le.mpr hn) _)
  have h' : Real.log (M / δ) < ((n : ℝ) + 1)*r :=
    lt_of_lt_of_le ((div_lt_iff₀ hd).mp h)
      (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hδ).mp ((Real.log_lt_iff_lt_exp (div_pos hM hδ)).mp h')

/-- The exact finite-order residual. Only the angular constant controls
the exponential factor, so its derivative vanishes in the log jets. -/
def residual (Φ : Point → ℝ) (r : ℝ → ℝ) (c : Point → ℝ) (n : ℕ) (p : Point) :=
  Φ p + Real.exp (-(((n : ℝ) + 1)*r p.1)) * c p

variable {r : ℝ → ℝ} {c : Point → ℝ}

theorem finiteGradient (hd : 0 < d) (hM : 0 < M) (hδ : 0 < δ)
    (hn : cutoff d M δ ≤ n) (hr : d ≤ r x.1)
    (hΦ : DifferentiableAt ℝ Φ x) (hc : DifferentiableAt ℝ c x)
    (bound : gap c x ≤ M) (lower : δ ≤ gap Φ x)
    (matchEq : residual Φ r c n x = 0) :
    grad (residual Φ r c n) x ≠ 0 := by
  let e := Real.exp (-(((n : ℝ) + 1)*r x.1))
  have he : 0 < e := Real.exp_pos _
  have hs := hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2
  have hf := (hΦ.comp x.2 hs.differentiableAt).hasFDerivAt
  have hg := (hc.comp x.2 hs.differentiableAt).hasFDerivAt
  have deriv : grad (residual Φ r c n) x = grad Φ x + e • grad c x :=
    (hf.add (hg.const_mul e)).fderiv
  intro hz
  have p : Φ x = -(e * c x) := eq_neg_of_add_eq_zero_left matchEq
  have q : grad Φ x = -(e • grad c x) := eq_neg_of_add_eq_zero_left (deriv.symm.trans hz)
  have eq : gap Φ x = e * gap c x := by
    unfold gap
    rw [p,q,abs_neg,abs_mul,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_add]
  rw [eq] at lower
  exact (not_lt_of_ge (lower.trans (mul_le_mul_of_nonneg_left bound he.le)))
    (cutoffBound hd hM hδ hn hr)

/-- Through a finite-order zero with nonvanishing jet derivative,
the angular coordinate itself parametrizes a local analytic path of zeros. -/
def Lift (F : Point → ℝ) (p : Point) : Prop :=
  ∃ q : ℝ → Plane, AnalyticAt ℝ q p.1 ∧ q p.1 = p.2 ∧
    ∀ᶠ k in 𝓝 p.1, F (k,q k) = 0

private theorem zeroGraph {G : Plane → ℝ} {p : Plane} (hG : AnalyticAt ℝ G p)
    (hz : G p = 0) (hn : fderiv ℝ G p (0,1) ≠ 0) :
    ∃ b : ℝ → Plane, AnalyticAt ℝ b p.1 ∧ b p.1 = p ∧
      ∀ᶠ k in 𝓝 p.1, (b k).1 = k ∧ G (b k) = 0 := by
  have a : ContinuousAt (fun u => fderiv ℝ G u (0,1)) p :=
    hG.fderiv.continuousAt.clm_apply continuousAt_const
  obtain ⟨O,hO,ho,hp⟩ := eventually_nhds_iff.mp
    (hG.eventually_analyticAt.and (a.eventually_ne hn))
  let T := O ∩ G ⁻¹' {0}
  have tr : Transverse T := by
    intro y hy
    obtain ⟨ha,hb⟩ := hO y hy.1
    refine ⟨G,ha,hb,?_⟩
    filter_upwards [ho.mem_nhds hy.1] with u hu
    exact ⟨fun h => h.2,fun h => ⟨hu,h⟩⟩
  obtain ⟨b,hb,hb',he,_⟩ := localGraph tr (show p ∈ T from ⟨hp,hz⟩)
  exact ⟨b,hb,hb',he.mono (fun _ h => ⟨h.2,h.1.2⟩)⟩

theorem liftOfGrad {F : Point → ℝ} (hF : AnalyticAt ℝ F x)
    (hz : F x = 0) (hn : grad F x ≠ 0) : Lift F x := by
  obtain ⟨v,hv⟩ : ∃ v : Plane, grad F x v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let p : Plane := (x.1,0)
  let U := fun q : Plane => (q.1,x.2 + q.2 • v)
  have hp : U p = x := by simp [U,p]
  have hu : AnalyticAt ℝ U p :=
    analyticAt_fst.prod (analyticAt_const.add (analyticAt_snd.fun_smul analyticAt_const))
  have hU := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((hasFDerivAt_const x.2 p).add (hasFDerivAt_snd.smul_const v))
  have eq : fderiv ℝ U p (0,1) = ((0 : ℝ),v) := by
    rw [show fderiv ℝ U p = _ from hU.fderiv]
    simp
  have ha : AnalyticAt ℝ F (U p) := hp.symm ▸ hF
  have ne : fderiv ℝ (F ∘ U) p (0,1) ≠ 0 := by
    rw [fderiv_comp p ha.differentiableAt hu.differentiableAt,ContinuousLinearMap.comp_apply,eq,hp]
    have d : grad F x = (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ ℝ Plane) :=
      (hF.differentiableAt.hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
    rw [d] at hv
    exact hv
  obtain ⟨b,hb,eb,he⟩ := zeroGraph (ha.comp hu) (by simp [hp,hz]) ne
  have ab : AnalyticAt ℝ (U ∘ b) p.1 := hu.comp_of_eq hb eb
  refine ⟨Prod.snd ∘ U ∘ b,analyticAt_snd.comp ab,?_,?_⟩
  · change (U (b p.1)).2 = x.2
    rw [eb,hp]
  · apply he.mono
    intro k hk
    have e : (k,(U (b k)).2) = U (b k) := Prod.ext hk.1.symm rfl
    exact (congrArg F e).trans hk.2

private theorem bounded {E : Type} [NormedAddCommGroup E] (compact : IsCompact C)
    {a : ℕ → Point → E} {b : Point → E} (hb : ContinuousOn b C)
    (h : TendstoUniformlyOn a b atTop C) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in atTop, ∀ x ∈ C, ‖a n x‖ ≤ m := by
  obtain ⟨m,hm⟩ := compact.exists_bound_of_continuousOn hb
  refine ⟨|m|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with n hn
  intro p hp
  have e := hn p hp
  rw [dist_comm,dist_eq_norm] at e
  exact (norm_le_insert' _ (b p)).trans
    (add_le_add ((hm p hp).trans (le_abs_self m)) e.le)

private theorem gradContinuous (h : AnalyticOnNhd ℝ Φ C) :
    ContinuousOn (grad Φ) C := by
  apply (h.fderiv.continuousOn.clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ Plane))).congr
  intro p hp
  exact ((h p hp).differentiableAt.hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- Analytic finite matching on a compact middle band. One may take S n
empty for the finitely many orders before the matching estimates start.
No assertion is needed at zeros outside all the closed tails. -/
theorem regularTail (compact : IsCompact C) (contains : ∀ n, S n ⊆ C)
    (hΦ : AnalyticOnNhd ℝ Φ C)
    (rate : AnalyticOnNhd ℝ r (Prod.fst '' C)) (ratePos : ∀ x ∈ C, 0 < r x.1)
    (lim : ∀ x ∈ C, (∀ n, x ∈ tail S n) → Φ x = 0 → Tested Φ x)
    {a : ℕ → Point → ℝ} {b : Point → ℝ}
    (ha : ∀ᶠ n in atTop, AnalyticOnNhd ℝ (a n) C)
    (hb : ContinuousOn b C) (hg : ContinuousOn (grad b) C)
    (conv : TendstoUniformlyOn a b atTop C)
    (gradConv : TendstoUniformlyOn (fun n => grad (a n)) (grad b) atTop C)
    (matched : ∀ᶠ n in atTop, ∀ x ∈ S n, residual Φ r (a n) n x = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S n,
      grad (residual Φ r (a n) n) x ≠ 0 ∧ Lift (residual Φ r (a n) n) x := by
  obtain ⟨N,δ,hδ,hgap⟩ := eventualMargin compact contains hΦ.continuousOn
    (gradContinuous hΦ) lim
  have hrate : ContinuousOn (fun x : Point => r x.1) C :=
    rate.continuousOn.comp continuous_fst.continuousOn (mapsTo_image _ _)
  obtain ⟨d,hd,hd'⟩ := compact.exists_forall_le' hrate ratePos
  obtain ⟨m,hm,hm'⟩ := bounded compact hb conv
  obtain ⟨l,hl,hl'⟩ := bounded compact hg gradConv
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (cutoff d (m+l) δ),
    ha,hm',hl',matched] with n hn hc han hmn hln hz
  intro x hx
  have hp := contains n hx
  have coeff : gap (a n) x ≤ m + l := by
    simpa [gap,Real.norm_eq_abs] using add_le_add (hmn x hp) (hln x hp)
  have hF := hΦ x hp
  have hA := han x hp
  have ne := finiteGradient hd (add_pos hm hl) hδ hc (hd' x hp)
    hF.differentiableAt hA.differentiableAt coeff (hgap n hn x hx) (hz x hx)
  refine ⟨ne,liftOfGrad ?_ (hz x hx) ne⟩
  have hr : AnalyticAt ℝ (fun p : Point => r p.1) x :=
    (rate _ (mem_image_of_mem _ hp)).comp analyticAt_fst
  have hE : AnalyticAt ℝ (fun p : Point => -(((n : ℝ) + 1)*r p.1)) x :=
    (analyticAt_const.fun_mul hr).neg
  exact hF.fun_add ((analyticAt_rexp.comp hE).fun_mul hA)

#print axioms tested_grad
#print axioms eventualMargin
#print axioms cutoffBound
#print axioms finiteGradient
#print axioms liftOfGrad
#print axioms regularTail

end PC3461.Projection.Band
end
