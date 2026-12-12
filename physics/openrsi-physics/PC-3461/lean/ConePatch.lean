import ConeSection
import HopfAction

/- Obtain a unitary or antiunitary action on each homogeneous
section from the arbitrary differential of the spacetime isometry. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Cone
open Hopf Global AdSGeometry

variable {a b : Space} {s : Set E} {f : E → E} {x : E} {m j : ℝ}

def image (b : Space) (f : E → E) (x : E) := z b ∘ f ∘ leaf x

theorem image_smooth (b : Space) (x : E) {u : Tangent}
    (h : f (leaf x u) ∈ band) (cf : ContDiffAt ℝ 2 f (leaf x u)) :
    ContDiffAt ℝ 2 (image b f x) u :=
  (Hopf.smooth b h).comp u (cf.comp u (smooth_leaf x).contDiffAt)

theorem dimage (b : Space) (x : E) {u : Tangent}
    (h : f (leaf x u) ∈ band) (cf : DifferentiableAt ℝ f (leaf x u)) (v : Tangent) :
    fderiv ℝ (image b f x) u v = Dz b (f (leaf x u)) (AdSGeometry.D f (leaf x u) (inc v)) :=
  DFunLike.congr_fun ((((Hopf.smooth b h).differentiableAt (by norm_num)).hasFDerivAt.comp u
    (cf.hasFDerivAt.comp u (dleaf x u))).fderiv) v

theorem transport (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K m a.G a.P a.Q) (mb : Homogeneous b.K m b.G b.P b.Q)
    (h : Scaled a b s f 1 j) {y : Domain} (hy : leaf x y.2 ∈ s) (w : Domain) :
    let F := radial (spherical a x)
    let H := radial (image b f x)
    normSq (fderiv ℝ H y w) = normSq (fderiv ℝ F y w) ∧
    contact (H y) (fderiv ℝ H y w) = j * contact (F y) (fderiv ℝ F y w) := by
  dsimp only
  have hx : leaf x y.2 ∈ band := h.left _ hy
  have ht : f (leaf x y.2) ∈ band := h.right _ hy
  have d := image_smooth b x ht (h.smooth _ hy)
  have e := spherical_smooth a x hx
  rw [dradial (d.differentiableAt (by norm_num)),dradial (e.differentiableAt (by norm_num)),
    dimage b _ ht (h.df hy),dspherical _ _ hx]
  obtain ⟨l,c⟩ := Hopf.transport ha hb ma mb h hy (tangent w.2)
  constructor
  · simp only [image,spherical,Function.comp_apply]
    rw [norm_sum _ _ _ _ (Hopf.unit b _) (Hopf.orthogonal b ht _),
      norm_sum _ _ _ _ (Hopf.unit a _) (Hopf.orthogonal a hx _),l]
  · simp only [radial,image,spherical,Function.comp_apply,contact_sum,c]
    ring

theorem patch (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K m a.G a.P a.Q) (mb : Homogeneous b.K m b.G b.P b.Q)
    (h : Scaled a b s f 1 j) (hx : x ∈ s) :
    ∃ M, Unitary M j ∧ ∀ᶠ p in 𝓝 (tail x), z b (f (leaf x p)) = M (z a (leaf x p)) := by
  have cs := coordinate ha ma (show x ∈ band from h.left x hx)
  have ct := image_smooth b x (u := tail x) (f:=f) (h.right _ hx) (h.smooth _ hx)
  have n : ∀ᶠ y in 𝓝 ((1,tail x):Domain), leaf x y.2 ∈ s :=
    ((smooth_leaf x).continuous.comp continuous_snd).continuousAt.eventually
      (h.dom.eventually_mem hx)
  have sg : j^2=1 := by simpa using h.sign
  obtain ⟨M,u,d⟩ := cs.compare (radial_smooth (y:=(1,tail x)) ct) sg
    (n.mono (fun _ hy => transport ha hb ma mb h hy))
  refine ⟨M,u,?_⟩
  have e : Tendsto (fun p : Tangent => ((1:ℝ),p)) (𝓝 (tail x)) (𝓝 (1,tail x)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [e.eventually d] with y hy
  simpa [radial,image,spherical] using hy

/-- Two real linear maps agreeing on an open spherical patch agree
everywhere, including when the patch is specified by a regular lift. -/
theorem determine (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q)
    (hx : x ∈ band) {M N : Endo}
    (h : ∀ᶠ y in 𝓝 x, M (z a y) = N (z a y)) : M=N := by
  have h₀ : ∀ᶠ y in 𝓝 ((1,tail x):Domain), M (radial (spherical a x) y) =
      N (radial (spherical a x) y) := by
    have p : Tendsto (fun y : Domain => leaf x y.2) (𝓝 (1,tail x)) (𝓝 x) :=
      ((smooth_leaf x).continuous.comp continuous_snd).continuousAt
    filter_upwards [p.eventually h] with y hy
    rw [radial,map_smul,map_smul]
    exact congrArg (y.1 • ·) hy
  have eq : (⇑M) =ᶠ[𝓝 (radial (spherical a x) (1,tail x))] ⇑N := (coordinate ha ma hx).open_nhds (p := fun z => M z=N z) h₀
  exact (M.hasFDerivAt.congr_of_eventuallyEq eq.symm).unique N.hasFDerivAt

#print axioms transport
#print axioms patch
#print axioms determine
end PC3461.Cone
end
