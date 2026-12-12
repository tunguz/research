import ThroatCandidate

/- At a single fixed base point the vertical restriction of a local
isometry has a locally constant target base. In the homogeneous case
its angular component is unitary or antiunitary in Hopf coordinates. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry Cone

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {x : E} {X Y μ : ℝ} {φ : Map q w}
  {s : Set E} {f : E → E} {j : ℝ}

def observed (a : Space) (φ : Map q w) (X Y : ℝ) (x : E) :=
  φ (X,Y,orbit q (ang a x))

def predicted (a : Space) (w : (ZMod n)ˣ) (V R : ℝ) (U : Endo) (h : Unitary U j) (x : E) :=
  (V,R,descend w U h (ang a x))

theorem observed_cont (src : Complete φ X Y) (a : Space) (hx : x ∈ band) :
    ContinuousAt (observed a φ X Y) x := by
  have c : ContinuousAt (fun z => (X,Y,orbit q (ang a z))) x :=
    continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds
      ((orbit_cont q).continuousAt.comp (ang_cont a hx)))
  exact (φ.continuousAt (src (orbit q (ang a x)))).tendsto.comp c.tendsto

theorem predicted_cont (a : Space) (w : (ZMod n)ˣ) (V R : ℝ)
    (U : Endo) (h : Unitary U j) (hx : x ∈ band) :
    ContinuousAt (predicted a w V R U h) x :=
  continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds
    ((orbit_cont w).continuousAt.comp ((action_cont U h).continuousAt.comp (ang_cont a hx))))

theorem constant_base (k : Scaled a b s f 1 j) (hx : x ∈ s) :
    ∀ᶠ p in 𝓝 (tail x), v (f (Cone.leaf x p)) = v (f x) ∧
      r (f (Cone.leaf x p)) = r (f x) := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (((smooth_leaf x).continuous.tendsto
    (tail x)) (k.dom.mem_nhds hx))
  let B := v.prod r
  let F := B ∘ f ∘ Cone.leaf x
  have d (p) (hp : p ∈ Metric.ball (tail x) ε) :
      HasFDerivAt F (0 : Tangent →L[ℝ] ℝ × ℝ) p := by
    have eq : B.comp ((AdSGeometry.D f (Cone.leaf x p)).comp inc) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      have e := memV.mp (k.vert _ (sub hp) _ (tangent u))
      exact Prod.ext e.1 e.2
    rw [← eq]
    exact B.hasFDerivAt.comp p ((k.df (sub hp)).hasFDerivAt.comp p (dleaf _ _))
  filter_upwards [Metric.ball_mem_nhds (tail x) he] with p hp
  have e := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball _ _).isPreconnected
    (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) (fun z hz => (d z hz).fderiv)
    hp (Metric.mem_ball_self he)
  exact Prod.mk.inj e

theorem patch (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (loc : Local a b φ) (src : Complete φ X Y) (hx : x ∈ band)
    (reg : observed a φ X Y x ∈ projection b w '' band) :
    ∃ (V R j : ℝ) (U : Endo) (h : Unitary U j), j^2=1 ∧
      observed a φ X Y =ᶠ[𝓝 x] predicted a w V R U h := by
  let z : E := (X,Y,tail x)
  obtain ⟨s,f,hz,iso,rep⟩ := loc z hx (src _) reg
  obtain ⟨j,sg,sc⟩ := iso.unitScale (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  obtain ⟨U,h,eq⟩ := Cone.patch ha hb ma mb sc hz
  refine ⟨v (f z),r (f z),j,U,h,sg,?_⟩
  have ne := ((smooth_leaf z).continuous.tendsto (tail z)).eventually (iso.dom.eventually_mem hz)
  have t : Tendsto tail (𝓝 x) (𝓝 (tail z)) := tail.continuous.tendsto x
  filter_upwards [t.eventually ne,t.eventually (constant_base sc hz),t.eventually eq]
    with y hy base ey
  change φ (projection a q (Cone.leaf z (tail y))) = _
  rw [← rep _ hy]
  refine Prod.ext base.1 (Prod.ext base.2 (congrArg (orbit w) (Subtype.ext (change_inj ?_))))
  rw [action_change]
  exact ey

#print axioms constant_base
#print axioms patch
end PC3461.Throat
end
