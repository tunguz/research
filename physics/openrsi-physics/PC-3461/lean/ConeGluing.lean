import ConeOverlap
import ConePatch
import HopfLabels

/- A spherical motion determined on a single regular patch determines
the orbit map on the entire universal section. The freedom to change
a lift by a deck element disappears after taking the target orbit. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Cone
open Global Hopf AdSGeometry LensTorus

def ang (a : Space) (x : E) : S3 := Global.point (X x) (Global.phase a x)
theorem ang_val (a : Space) (x : E) : (ang a x).val = change (z a x) := by
  change _ = change (change (ang a x))
  rw [change_change]

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space} {x : E}
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {μ j k : ℝ} {M N : Endo}
theorem ang_cont (a : Space) (hx : x ∈ band) : ContinuousAt (ang a) x := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  exact change_cont.continuousAt.comp ((Hopf.smooth a hx).continuousAt) |>.congr_of_eventuallyEq
    (Eventually.of_forall (ang_val a))

def deckLinear (θ : Torus) : Endo :=
  (ContinuousLinearMap.mul ℝ ℂ (θ.1.toCircle:ℂ) |>.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (ContinuousLinearMap.mul ℝ ℂ (conj (θ.2.toCircle:ℂ)) |>.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem deck_linear (θ : Torus) (p : S3) : change (rotateS θ p) = deckLinear θ (change p) := by
  change ((θ.1.toCircle:ℂ)*p.val.1,conj ((θ.2.toCircle:ℂ)*p.val.2)) =
    ((θ.1.toCircle:ℂ)*p.val.1,conj (θ.2.toCircle:ℂ)*conj p.val.2)
  rw [map_mul]

def descend (w : (ZMod n)ˣ) (M : Endo) (h : Unitary M j) := orbit w ∘ action M h

theorem unique (ha : Twisted a) (ma : Homogeneous a.K μ a.G a.P a.Q)
    (hx : x ∈ band) (h : Unitary M j) (g : Unitary N k)
    (eq : ∀ᶠ y in 𝓝 x, descend w M h (ang a y) = descend w N g (ang a y)) :
    descend w M h = descend w N g := by
  let A := action M h
  let B := action N g
  obtain ⟨θ,hθ,e⟩ := (orbit_eq w (A (ang a x)) (B (ang a x))).mp eq.self_of_nhds
  let d : deck w := ⟨θ,hθ⟩
  have ex : ∀ᶠ y in 𝓝 x, ∀ t : deck w, t ≠ d →
      rotateS t.val (A (ang a y)) ≠ B (ang a y) := by
    apply eventually_all.mpr
    intro t
    by_cases u : t=d
    · exact Eventually.of_forall (fun _ hn => (hn u).elim)
    have ne : rotateS t.val (A (ang a x)) ≠ B (ang a x) := fun he =>
      u (deck_free w _ (A (ang a x)).property (congrArg Subtype.val (he.trans e.symm)))
    have left : ContinuousAt (fun y => rotateS t.val (A (ang a y))) x :=
      (continuous_const_vadd t.val).continuousAt.comp
        ((action_cont M h).continuousAt.comp (ang_cont a hx))
    have right : ContinuousAt (fun y => B (ang a y)) x :=
      (action_cont N g).continuousAt.comp (ang_cont a hx)
    exact ((left.prodMk_nhds right).eventually (isOpen_ne_fun continuous_fst continuous_snd
      |>.eventually_mem (show (rotateS t.val (A (ang a x)), B (ang a x)) ∈
        {p : S3 × S3 | p.1 ≠ p.2} from ne))).mono (fun _ hy _ => hy)
  have e' : (deckLinear θ).comp M = N := by
    apply determine ha ma hx
    filter_upwards [ex,eq] with y ey hy
    obtain ⟨t,ht,et⟩ := (orbit_eq w (A (ang a y)) (B (ang a y))).mp hy
    have e₀ : (⟨t,ht⟩ : deck w) = d := by
      by_contra hn
      exact ey _ hn et
    have t₀ : t=θ := congrArg Subtype.val e₀
    subst t
    have u := congrArg (fun p : S3 => change p) et
    simp only [A,B,deck_linear,action_change] at u
    exact u
  funext p
  apply (orbit_eq w _ _).mpr
  refine ⟨θ,hθ,Subtype.ext (change_inj ?_)⟩
  rw [deck_linear,action_change,action_change]
  exact DFunLike.congr_fun e' _

/-- Locally defined motions glue even when the regular overlap is
not simply connected. The target orbit map is single-valued. -/
theorem glue (ha : Twisted a) (ma : Homogeneous a.K μ a.G a.P a.Q)
    (hb : Twisted b) (φ : Spacetime q ≃ₜ Spacetime w)
    (local_form : ∀ x ∈ common a b q w φ, ∃ (M : Endo) (h : Unitary M j),
      ∀ᶠ y in 𝓝 x, (φ (projection a q y)).2.2 = descend w M h (ang a y)) :
    ∃ (M : Endo) (h : Unitary M j),
      ∀ x ∈ band, (φ (projection a q x)).2.2 = descend w M h (ang a x) := by
  let S := common a b q w φ
  have c := common_connected ha hb φ
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp c.1
  have step (x : S) := local_form x x.property
  choose A h rep using step
  let L := fun x : S => descend w (A x) (h x)
  have lc : IsLocallyConstant L := by
    apply (IsLocallyConstant.iff_eventually_eq L).mpr
    intro x
    have cx : ContinuousAt ((↑) : S → E) x := continuous_subtype_val.continuousAt
    filter_upwards [cx.eventually (rep x).eventually_nhds] with y hy
    exact unique ha ma y.property.1 (h y) (h x) (((rep y).and hy).mono (fun _ e => e.1.symm.trans e.2))
  obtain ⟨p,hp⟩ := c.1.nonempty
  let z₀ : S := ⟨p,hp⟩
  have ce : EqOn (fun y => (φ (projection a q y)).2.2) (fun y => L z₀ (ang a y)) S := by
    intro y hy
    let t : S := ⟨y,hy⟩
    rw [← lc.apply_eq_of_preconnectedSpace t z₀]
    exact (rep t).self_of_nhds
  refine ⟨A z₀,h z₀,fun x hx => ?_⟩
  have f : ContinuousAt (fun y => (φ (projection a q y)).2.2) x :=
    (φ.continuous.continuousAt.comp ((localChart ha q).continuousAt hx)).snd.snd
  have g : ContinuousAt (fun y => L z₀ (ang a y)) x :=
    (orbit_cont w).continuousAt.comp ((action_cont _ _).continuousAt.comp (ang_cont a hx))
  have nd : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (c.2 hx)
  exact tendsto_nhds_unique_of_eventuallyEq (f.tendsto.mono_left nhdsWithin_le_nhds)
    (g.tendsto.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono (fun _ hy => ce hy))

#print axioms unique
#print axioms glue
end PC3461.Cone
end
