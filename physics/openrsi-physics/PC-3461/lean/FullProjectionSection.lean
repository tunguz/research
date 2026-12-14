import FullProjection
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A compact section in (U,h), the pole at U = A and the projection
to c = (a U - h)/(A - U). Here A denotes the logarithmic volume U_A. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection

def axis (A : ℝ) (a : ℝ → ℝ) (p : Plane) : Plane :=
  (p.2, a p.2 - p.1 * (A - p.2))

def offset (a : ℝ → ℝ) (q : Plane) := a q.1 - q.2

def shots (A : ℝ) (a : ℝ → ℝ) (C : Set Plane) : Set Plane :=
  {p | p.1 ≠ 0 ∧ p.2 < A ∧ axis A a p ∈ C}

/-- Algebraic form of the regular quadratic pole in the displacement
variable. Only a germ at that point is required. -/
structure Section (A : ℝ) (a β : ℝ → ℝ) (C : Set Plane) : Prop where
  compact : IsCompact C
  affine : ∀ U, AnalyticAt ℝ a U
  pole : ∀ q ∈ C, q.1 = A → q.2 = a A
  coeff : AnalyticAt ℝ β 0
  positive : 0 < β 0
  germ : ∀ᶠ q in 𝓝 ((A, a A) : Plane),
    q ∈ C ↔ A - q.1 = (offset a q)^2 * β (offset a q)

/-- The stable test is local. Its partial derivatives are in (U,h)
coordinates and depend on the point being tested. -/
def Simple (A : ℝ) (a : ℝ → ℝ) (C : Set Plane) : Prop :=
  ∀ p ∈ shots A a C, ∃ Φ : Plane → ℝ, AnalyticAt ℝ Φ (axis A a p) ∧
    (∀ᶠ q in 𝓝 (axis A a p), q ∈ C ↔ Φ q = 0) ∧
    let D := fderiv ℝ Φ (axis A a p)
    D (1,0) + (deriv a p.2 + p.1) * D (0,1) ≠ 0

variable {A : ℝ} {a β : ℝ → ℝ} {C : Set Plane} {p : Plane}

theorem directional {Φ : Plane → ℝ} (ha : AnalyticAt ℝ a p.2)
    (hΦ : AnalyticAt ℝ Φ (axis A a p)) :
    let D := fderiv ℝ Φ (axis A a p)
    fderiv ℝ (Φ ∘ axis A a) p (0,1) = D (1,0) + (deriv a p.2 + p.1) * D (0,1) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have he := h₂.prodMk ((ha.differentiableAt.hasFDerivAt.comp p h₂).sub
    (h₁.mul ((hasFDerivAt_const (𝕜 := ℝ) A p).sub h₂)))
  let D := fderiv ℝ Φ (axis A a p)
  have eq : D (1,deriv a p.2 + p.1) = D (1,0) + (deriv a p.2 + p.1) * D (0,1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hd := hΦ.differentiableAt.hasFDerivAt.comp p he
  dsimp only
  rw [hd.fderiv]
  rw [ContinuousLinearMap.comp_apply]
  apply Eq.trans _ eq
  apply congrArg D
  simp

namespace Section

variable (H : Section A a β C)
include H

theorem affineCont : Continuous a := continuous_iff_continuousAt.mpr
  fun x => (H.affine x).continuousAt

theorem axisCont : Continuous (axis A a) :=
  continuous_snd.prodMk ((H.affineCont.comp continuous_snd).sub
    (continuous_fst.mul (continuous_const.sub continuous_snd)))

theorem trans (simple : Simple A a C) : Transverse (shots A a C) := by
  intro p hp
  obtain ⟨Φ,hΦ,he,hn⟩ := simple p hp
  have h₁ := analyticAt_fst (𝕜 := ℝ) (p := p)
  have h₂ := analyticAt_snd (𝕜 := ℝ) (p := p)
  have h : AnalyticAt ℝ (axis A a) p :=
    h₂.prod (((H.affine p.2).comp h₂).sub (h₁.mul (analyticAt_const.sub h₂)))
  refine ⟨Φ ∘ axis A a,hΦ.comp h,?_,?_⟩
  · rw [directional (H.affine p.2) hΦ]
    exact hn
  · filter_upwards [h.continuousAt.tendsto.eventually he,
      continuous_fst.continuousAt.eventually_ne hp.1,
      (isOpen_lt continuous_snd continuous_const).mem_nhds hp.2.1] with q hq hne hlt
    exact ⟨fun hx => hq.mp hx.2.2, fun hx => ⟨hne,hlt,hq.mpr hx⟩⟩

/-- No finite slope can approach the deleted pole, since the equation
would imply 1 = c² (A - U) β(c(A - U)) there. -/
theorem closed : IsClosed {p : Plane | p.2 < A ∧ axis A a p ∈ C} := by
  refine isClosed_iff_frequently.mpr ?_
  intro p freq
  have hm : axis A a p ∈ C :=
    isClosed_iff_frequently.mp (H.compact.isClosed.preimage H.axisCont) p
      (freq.mono (fun _ h => h.2))
  have hl : p.2 ≤ A :=
    isClosed_iff_frequently.mp (isClosed_le continuous_snd continuous_const) p
      (freq.mono (fun _ h => h.1.le))
  refine ⟨hl.lt_of_ne ?_,hm⟩
  intro he
  have heq : axis A a p = (A,a A) := by simp [axis,he]
  let V := fun q : Plane => A - q.2
  let L := fun q : Plane => q.1 * V q
  have hV : Continuous V := continuous_const.sub continuous_snd
  have hL : Continuous L := continuous_fst.mul hV
  have hb : ContinuousAt β (L p) := by
    simpa [L,V,he] using H.coeff.continuousAt
  have hc : ContinuousAt (fun q : Plane => q.1^2 * V q * β (L q)) p :=
    ((continuous_fst.continuousAt.pow 2).mul hV.continuousAt).mul
      (hb.comp hL.continuousAt)
  have hg := H.germ
  rw [← heq] at hg
  have hs := hc.eventually_ne (show p.1^2 * V p * β (L p) ≠ 1 by simp [V,he])
  obtain ⟨q,hq,hg',hne⟩ := (freq.and_eventually
    ((H.axisCont.continuousAt.tendsto.eventually hg).and hs)).exists
  apply hne
  have hr := hg'.mp hq.2
  have hr' : V q = (q.1 * V q)^2 * β (L q) := by
    simpa [offset,axis,V,L] using hr
  apply mul_left_cancel₀ (sub_ne_zero.mpr hq.1.ne' : V q ≠ 0)
  calc
    _ = (q.1 * V q)^2 * β (L q) := by ring
    _ = _ := by rw [mul_one]; exact hr'.symm

theorem proper {ray : Set ℝ} (ho : IsOpen ray) (hn : ∀ c ∈ ray, c ≠ 0) :
    ProperOver (shots A a C) ray := by
  intro c hc
  obtain ⟨I,hk,hi,hs⟩ := exists_compact_subset ho hc
  refine ⟨I,mem_interior_iff_mem_nhds.mp hi,?_⟩
  have eq : shots A a C ∩ Prod.fst ⁻¹' I =
      {p : Plane | p.2 < A ∧ axis A a p ∈ C} ∩ Prod.fst ⁻¹' I := by
    ext p
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hn _ (hs h.2),h.1⟩,h.2⟩⟩
  rw [eq]
  refine (hk.prod (H.compact.image continuous_fst)).of_isClosed_subset
    (H.closed.inter (hk.isClosed.preimage continuous_fst)) ?_
  intro p hp
  exact ⟨hp.2,axis A a p,hp.1.2,rfl⟩

/-- Uniform localization from compactness, including possible components
outside the germ. Here w is the signed reciprocal of c. -/
theorem nearPole {P : Plane → Prop} (hP : ∀ᶠ q in 𝓝 ((A, a A) : Plane), P q) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ q ∈ C, A - q.1 = w * offset a q → P q := by
  obtain ⟨O,hO,ho,hp⟩ := eventually_nhds_iff.mp hP
  have hD : Continuous (offset a) :=
    (H.affineCont.comp continuous_fst).sub continuous_snd
  let N := {z : ℝ × Plane | A - z.2.1 ≠ z.1 * offset a z.2} ∪ Prod.snd ⁻¹' O
  have hn : IsOpen N := (isOpen_ne_fun
    (continuous_const.sub (continuous_fst.comp continuous_snd))
    (continuous_fst.mul (hD.comp continuous_snd))).union (ho.preimage continuous_snd)
  have sub : ({0} : Set ℝ) ×ˢ C ⊆ N := by
    rintro ⟨w,q⟩ ⟨hw,hq⟩
    change w = 0 at hw
    subst w
    by_cases e : q.1 = A
    · have eq : q = (A,a A) := Prod.ext e (H.pole _ hq e)
      right
      exact show q ∈ O by rwa [eq]
    · left
      simpa [sub_eq_zero] using Ne.symm e
  obtain ⟨U,V,hu,_,h0,hC,hUV⟩ := generalized_tube_lemma isCompact_singleton H.compact hn sub
  filter_upwards [hu.mem_nhds (h0 (mem_singleton _))] with w hw
  intro q hq he
  exact hO q ((hUV (show (w,q) ∈ U ×ˢ V from ⟨hw,hC hq⟩)).resolve_left
    (fun h => h he))

/-- Degree one near infinity on both signed rays. The reciprocal map
y ↦ y β(y) has nonzero derivative at zero. -/
theorem reciprocal :
    ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 → ∃! p, Fiber (shots A a C) w⁻¹ p := by
  let f := fun y : ℝ => y * β y
  have hf : HasStrictDerivAt f (β 0) 0 := by
    have h := (hasStrictDerivAt_id (0 : ℝ)).mul H.coeff.hasStrictDerivAt
    simp only [id_eq,one_mul,zero_mul,add_zero] at h
    exact h
  let b := hf.localInverse f (β 0) 0 H.positive.ne'
  have hf0 : f 0 = 0 := by simp [f]
  have bl : ∀ᶠ y in 𝓝 (0 : ℝ), b (f y) = y := hf.eventually_left_inverse H.positive.ne'
  have br : ∀ᶠ w in 𝓝 (0 : ℝ), f (b w) = w := by
    simpa only [hf0] using hf.eventually_right_inverse H.positive.ne'
  have bz : b 0 = 0 := by simpa only [hf0] using bl.self_of_nhds
  have bc : ContinuousAt b 0 := by
    simpa only [hf0] using (hf.to_localInverse H.positive.ne').hasDerivAt.continuousAt
  have bt : Tendsto b (𝓝 0) (𝓝 0) := by
    have t := bc.tendsto
    rwa [bz] at t
  have bp : ∀ᶠ w in 𝓝 (0 : ℝ), 0 < β (b w) :=
    bt.eventually (H.coeff.continuousAt.tendsto.eventually
      (isOpen_Ioi.eventually_mem H.positive))
  let U := fun w => A - w * b w
  let Q := fun w => (U w,a (U w) - b w)
  have ucont : ContinuousAt U 0 := continuousAt_const.sub (continuousAt_id.mul bc)
  have qc : ContinuousAt Q 0 :=
    ucont.prodMk ((H.affineCont.continuousAt.comp ucont).sub bc)
  have qt : Tendsto Q (𝓝 0) (𝓝 (A,a A)) := by
    have t := qc.tendsto
    simpa [Q,U,bz] using t
  have oc : Continuous (offset a) :=
    (H.affineCont.comp continuous_fst).sub continuous_snd
  have ot : Tendsto (offset a) (𝓝 (A,a A)) (𝓝 0) := by
    simpa [offset] using (oc.tendsto (A,a A))
  have near := H.nearPole (H.germ.and (ot.eventually bl))
  filter_upwards [br,bp,qt.eventually H.germ,near] with w hbr hbp hg hn
  intro hw
  have bn : b w ≠ 0 := by
    intro e
    exact hw (hbr.symm.trans ((congrArg f e).trans hf0))
  have eq : w * b w = (b w)^2 * β (b w) := by
    calc
      _ = f (b w) * b w := congrArg (· * b w) hbr.symm
      _ = _ := by dsimp [f]; ring
  have hs : U w < A := sub_lt_self _ (eq.symm ▸ mul_pos (sq_pos_of_ne_zero bn) hbp)
  have hq : Q w ∈ C := hg.mpr (by simpa [Q,U,offset] using eq)
  have ha : axis A a (w⁻¹,U w) = Q w := by
    simp [axis,Q,U,inv_mul_cancel_left₀ hw]
  refine ⟨(w⁻¹,U w),⟨⟨inv_ne_zero hw,hs,ha.symm ▸ hq⟩,rfl⟩,?_⟩
  rintro ⟨c,u⟩ ⟨⟨_,hu,hq'⟩,he⟩
  change c = w⁻¹ at he
  subst c
  let q := axis A a (w⁻¹,u)
  have qr : A - q.1 = w * offset a q := by
    simp [q,axis,offset,mul_inv_cancel_left₀ hw]
  obtain ⟨hg',hl⟩ := hn q hq' qr
  have nz : offset a q ≠ 0 := by
    intro hh
    have e : A - u = 0 := by rw [hh,mul_zero] at qr; exact qr
    exact (sub_ne_zero.mpr (show u < A from hu).ne') e
  have fw : f (offset a q) = w := by
    apply mul_right_cancel₀ nz
    calc
      _ = (offset a q)^2 * β (offset a q) := by dsimp [f]; ring
      _ = A - q.1 := (hg'.mp hq').symm
      _ = _ := qr
  rw [fw] at hl
  refine Prod.ext rfl ?_
  change u = A - w * b w
  rw [hl,← qr]
  exact (sub_sub_cancel A u).symm

def Graph (S : Set Plane) (ray : Set ℝ) : Prop :=
  ∃ b : ℝ → Plane, AnalyticOnNhd ℝ b ray ∧
    (∀ c ∈ ray, ∀ p, Fiber S c p ↔ p = b c) ∧
    IsConnected (S ∩ Prod.fst ⁻¹' ray)

/-- The signed projections on the full section are both analytic graphs.
The assumptions are compactness, a quadratic pole, analytic affine
comparison and nonvanishing of the projected derivative at every shot. -/
theorem bothGraphs (simple : Simple A a C) :
    Graph (shots A a C) (Ioi 0) ∧ Graph (shots A a C) (Iio 0) := by
  have hp := H.reciprocal
  have tr := H.trans simple
  constructor
  · refine signedGraph isPreconnected_Ioi isOpen_Ioi tr
      (H.proper isOpen_Ioi (fun x hx => (show 0 < x from hx).ne')) ?_
    obtain ⟨w,hw,h⟩ := ((hp.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    exact ⟨w⁻¹, inv_pos.mpr h, hw (show 0 < w from h).ne'⟩
  · refine signedGraph isPreconnected_Iio isOpen_Iio tr
      (H.proper isOpen_Iio (fun x hx => (show x < 0 from hx).ne)) ?_
    obtain ⟨w,hw,h⟩ := ((hp.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
      self_mem_nhdsWithin).exists
    exact ⟨w⁻¹, inv_lt_zero.mpr h, hw (show w < 0 from h).ne⟩

theorem unique (simple : Simple A a C) (c : ℝ) (hc : c ≠ 0) :
    ∃! U : ℝ, U < A ∧ (U,a U - c * (A - U)) ∈ C := by
  have one : ∃! p, Fiber (shots A a C) c p := by
    have get {ray : Set ℝ} (g : Graph (shots A a C) ray) (h : c ∈ ray) :
        ∃! p, Fiber (shots A a C) c p := by
      obtain ⟨b,_,hb,_⟩ := g
      exact ⟨b c,(hb c h _).mpr rfl,fun p hp => (hb c h p).mp hp⟩
    rcases hc.lt_or_gt with h|h
    · exact get (H.bothGraphs simple).2 h
    · exact get (H.bothGraphs simple).1 h
  obtain ⟨⟨d,u⟩,⟨⟨_,hu,h⟩,he⟩,uniq⟩ := one
  change d = c at he
  subst d
  refine ⟨u,⟨hu,h⟩,?_⟩
  intro v hv
  exact congrArg Prod.snd (uniq (c,v) ⟨⟨hc,hv⟩,rfl⟩)

#print axioms directional
#print axioms proper
#print axioms reciprocal
#print axioms bothGraphs
#print axioms unique
end Section
end PC3461.Projection
end
