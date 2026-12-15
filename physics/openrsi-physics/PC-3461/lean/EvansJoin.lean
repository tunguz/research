import EvansShort
import EvansMeasurements

/-! Join the exact pieces with matching derivative at the interface.
Keep regularity at zero and the one-sided derivative at the rendezvous,
in addition to the weaker information used by the error estimate. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans.Pack

theorem left_slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : ℝ} (ha : a < c) {Y Z : ℝ → E} (hy : ContinuousOn Y (Ioc a c))
    (hz : ContinuousOn Z (Ioc a c)) (hd : ∀ t ∈ Ioo a c, HasDerivAt Y (Z t) t) :
    HasDerivWithinAt Y (Z c) (Iic c) c := by
  have hm : c ∈ Ioc a c := ⟨ha,le_rfl⟩
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo a c)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    ((hy c hm).mono Ioo_subset_Ioc_self) (Ioo_mem_nhdsLT ha) ?_
  apply ((hz c hm).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsLT ha) Ioo_subset_Ioc_self)).tendsto.congr'
  filter_upwards [Ioo_mem_nhdsLT ha] with x hx
  exact (hd x hx).deriv.symm

theorem splice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c b : ℝ} (ha : a < c) (hb : c ≤ b) {Y X : ℝ → E} {B : ℝ → E → E}
    (he : Y c = X c) (hc : ContinuousOn Y (Ioc a c))
    (hz : ContinuousOn (fun t => B t (Y t)) (Ioc a c))
    (hd : ∀ t ∈ Ioo a c, HasDerivAt Y (B t (Y t)) t)
    (hx : ∀ t ∈ Icc c b, HasDerivWithinAt X (B t (X t)) (Icc c b) t)
    (Z : ℝ → E) (hl : ∀ t ≤ c, Z t = Y t) (hr : ∀ t ≥ c, Z t = X t) :
    ∀ t ∈ Ioc a b, HasDerivWithinAt Z (B t (Z t)) (Ioc a b) t := by
  intro t ht
  rcases lt_trichotomy t c with h|rfl|h
  · rw [hl _ h.le]
    apply HasDerivAt.hasDerivWithinAt
    apply (hd t ⟨ht.1,h⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with r h'
    exact hl r (le_of_lt h')
  · have hL := (left_slope ha hc hz hd).congr (fun x h => hl x h) (hl _ le_rfl)
    have hR := (hx _ ⟨le_rfl,hb⟩).congr (fun x h => hr x h.1) (hr _ le_rfl)
    rw [he] at hL
    rw [hr _ le_rfl]
    refine (hL.union hR).mono ?_
    rw [Iic_union_Icc_eq_Iic hb]
    exact Ioc_subset_Iic_self
  · rw [hr _ h.le]
    have hR := (hx t ⟨h.le,ht.2⟩).congr (fun x hx' => hr x hx'.1) (hr _ h.le)
    apply hR.mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h), self_mem_nhdsWithin] with r h1 h2
    exact ⟨le_of_lt h1,h2.2⟩

structure Full (b : Side) extends Family b where
  initial_regular : ∀ s j, AtZero b (initial b s j) (col s j).y
  equation : ∀ s j, ∀ t ∈ Ioc (0:ℝ) 1, HasDerivWithinAt (col s j).y
    (motion b t s ((col s j).y t)) (Ioc 0 1) t

theorem full_exists (b : Side) : Nonempty (Full b) := by
  obtain ⟨Φ,h0,hΦ⟩ := continue_flow b
  let Q (s : Rate) (j : Fin 5) := Classical.choice (short_exists b s j)
  let R (s : Rate) (j : Fin 5) (x : ℝ) := Φ x s (hand b s j)
  let Y (s : Rate) (j : Fin 5) (x : ℝ) := if x ≤ cut b then (Q s j).y x else R s j x
  have hl (s j x) (h : x ≤ cut b) : Y s j x = (Q s j).y x := ite_eq_left h
  have hr (s j x) (h : cut b ≤ x) : Y s j x = R s j x := by
    rcases h.eq_or_lt with rfl|ht
    · rw [hl _ _ _ le_rfl,(Q s j).endpoint]; exact (h0 _ _).symm
    · exact ite_eq_right (not_le.mpr ht)
  have hd (s j) : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt (Y s j)
      (motion b x s (Y s j x)) (Ioc 0 1) x := by
    refine splice (B := fun x v => motion b x s v) (cut_pos b) (cut_lt b).le
      ((Q s j).endpoint.trans (h0 s _).symm) (Q s j).cont ?_ (Q s j).deriv
      (fun x h => hΦ x h s (hand b s j)) (Y s j) (hl s j) (hr s j)
    exact ((motion_cont_on b s).mono (Ioc_subset_Ioc_right (cut_lt b).le)).clm_apply (Q s j).cont
  let C (s : Rate) (j : Fin 5) : Column b s j := {
    y := Y s j
    z := fun x => motion b x s (Y s j x)
    cont := fun i => (continuous_apply i).comp_continuousOn
      (show ContinuousOn (Y s j) (Ioc (0:ℝ) 1) from
        fun t ht => (hd s j t ht).continuousWithinAt)
    deriv := fun t ht => hasDerivAt_pi.mp ((hd s j _ (Ioo_subset_Ioc_self ht)).hasDerivAt
      (Ioc_mem_nhds ht.1 ht.2))
    eqn := fun _ ht => (motion_iff b s (Ioo_subset_Ioc_self ht) _ _).mp rfl
    start := fun i => by
      obtain ⟨K,hK⟩ := (Q s j).start i
      refine ⟨K,?_⟩
      filter_upwards [hK,Ioc_mem_nhdsGT (cut_pos b)] with x hx hxt
      rwa [hl s j _ hxt.2] }
  refine ⟨⟨⟨C,?_⟩,?_,hd⟩⟩
  · intro j
    change Continuous (fun s => Y s j 1)
    simp only [hr _ _ _ (cut_lt b).le]
    exact (Φ 1).continuous.clm_apply (hand_cont b j)
  · intro s j h
    obtain ⟨ha,hc⟩ := (Q s j).initial_regular h
    exact ⟨(hl s j _ (cut_pos b).le).trans ha,hc.congr (fun x hx => hl s j x hx.2.le)⟩

def family (b : Side) : Full b := Classical.choice (full_exists b)

theorem radial_bounds : RadialBounds (family .inner).output (family .outer).output :=
  checked_bounds _ _

theorem radial_crossing :
    ∃ σ ∈ Ioo lo hi, ∃ v : Ix → ℝ, v ≠ 0 ∧
      (matching σ ((family .inner).output σ) ((family .outer).output σ)).mulVec v = 0 :=
  jets_cross radial_bounds

#print axioms splice
#print axioms full_exists
#print axioms radial_bounds
#print axioms radial_crossing
end PC3461.Evans.Pack
