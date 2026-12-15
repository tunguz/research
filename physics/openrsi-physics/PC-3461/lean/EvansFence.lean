import EvansLaunch
import Mathlib.Analysis.Calculus.MeanValue

/-! A vector comparison theorem for the coupled radial system. The
diagonal term keeps its sign. This is important at the irregular end,
where taking an absolute value of the diagonal loses the damping. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Evans.Pack

def act (T : System) (x : ℝ) (v : Vec) (i : Fin 20) :=
  ∑ j, value (T.a i j) x * v j

structure Fence (T : System) where
  d : ℝ → Vec
  dd : ℝ → Vec
  deriv : ∀ x ∈ Ioc (0:ℝ) 1, ∀ i, HasDerivAt (fun t => d t i) (dd x i) x
  low : ∀ x ∈ Ioc (0:ℝ) 1, ∀ i, x/10 ≤ d x i
  high : ∀ i, d 1 i ≤ 10^13
  near : ∀ (C : ℝ) (i : Fin 20), ∀ᶠ x in 𝓝[>] (0:ℝ), C*x ≤ d x i
  inward : ∀ x ∈ Ioc (0:ℝ) 1, ∀ (r : ℝ), 0 < r → ∀ (v : Vec) (i : Fin 20),
    (∀ j, |v j| ≤ r*d x j) → v i = r*d x i →
    act T x v i + r*x^2 ≤ value T.g x * (r*dd x i)

private theorem right_le {p q : ℝ → ℝ} {p' q' t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t)
    (h : p t ≤ q t) (hd : p t = q t → p' < q') : ∀ᶠ z in 𝓝[>] t, p z ≤ q z := by
  rcases h.lt_or_eq with h|h
  · have he : ∀ᶠ z in 𝓝 t, 0 < (q-p) z :=
      (hq.sub hp).continuousAt.eventually (lt_mem_nhds (sub_pos.mpr h))
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hz => (sub_pos.mp hz).le
  have ht : Tendsto (slope (q-p) t) (𝓝[>] t) (𝓝 (q'-p')) :=
    (hasDerivWithinAt_iff_tendsto_slope' <| lt_irrefl t).mp
      (hq.sub hp).hasDerivWithinAt
  filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.mpr (hd h))), self_mem_nhdsWithin]
    with z hz hzt
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, h, sub_self, sub_zero] at hz
  exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hzt)).mp hz)).le

variable {T : System} {a b r : ℝ} {E E' : ℝ → Vec}

private theorem face (D : Fence T) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (hr : 0 < r) (e e' : Vec)
    (hf : ∀ i, |value T.g x * e' i - act T x e i| < r*x^2)
    (h : ∀ j, |e j| ≤ r*D.d x j) (i : Fin 20) (he : e i = r*D.d x i) :
    e' i < r * D.dd x i := by
  apply lt_of_mul_lt_mul_left _ (T.pos x hx).le
  linarith [D.inward x hx r hr e i h he, (abs_lt.mp (hf i)).2]

theorem Fence.compare (D : Fence T) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 0 < r)
    (hc : ∀ i, ContinuousOn (fun t => E t i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∀ i, HasDerivAt (fun s => E s i) (E' t i) t)
    (hf : ∀ t ∈ Ico a b, ∀ i, |value T.g t * E' t i - act T t (E t) i| < r*t^2)
    (h0 : ∀ i, |E a i| ≤ r*D.d a i) :
    ∀ i, |E b i| ≤ r*D.d b i := by
  let U := {x | ∀ i, |E x i| ≤ r * D.d x i}
  have sub : Icc a b ⊆ Ioc (0:ℝ) 1 := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hclosed : IsClosed (U ∩ Icc a b) := by
    have hp : ContinuousOn (fun t i => |E t i|) (Icc a b) :=
      continuousOn_pi.mpr fun i => (hc i).abs
    have hq : ContinuousOn (fun t i => r * D.d t i) (Icc a b) :=
      continuousOn_pi.mpr fun i t ht =>
        ((D.deriv _ (sub ht) i).const_mul r).continuousAt.continuousWithinAt
    rw [inter_comm]
    exact (hp.prodMk hq).preimage_isClosed_of_isClosed isClosed_Icc OrderClosedTopology.isClosed_le'
  suffices Icc a b ⊆ U from this (right_mem_Icc.mpr hab)
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin h0
  rintro t ⟨he : ∀ i, |E t i| ≤ r * D.d t i, ht⟩
  have hx := sub (Ico_subset_Icc_self ht)
  apply eventually_all.mpr
  intro i
  have hu := (D.deriv _ hx i).const_mul r
  have h1 := right_le (hd t ht i) hu ((abs_le.mp (he i)).2)
    (face D hx hr _ _ (hf t ht) he i)
  have hn (j) : |value T.g t * (-E' t) j - act T t (-E t) j| < r*t^2 := by
    simpa only [act, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_sub_neg,
      abs_sub_comm] using hf t ht j
  have h2 := right_le (hd t ht i).fun_neg hu (neg_le.mp (abs_le.mp (he i)).1)
    (face D hx hr _ _ hn (by simpa only [Pi.neg_apply, abs_neg] using he) i)
  filter_upwards [h1,h2] with z hz hz'
  exact abs_le.mpr ⟨neg_le.mp hz',hz⟩

#print axioms Fence.compare
end PC3461.Evans.Pack
