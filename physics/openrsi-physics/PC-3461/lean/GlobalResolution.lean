import GaussianStatic
import GlobalWitness
import SphereMotion
import KerrRaw

/- The consequences of a normalized scalar solution and, in particular,
of the original smooth data. The horizon and spacetime equivalences
are tested on all the completed charts. The Einstein equation here
is an identity for the coordinate Ricci contraction in dimension five. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Resolution
open Global AdSGeometry LensTorus

variable {Λ : ℝ} {a b : Space} {m n : ℕ} [NeZero m] [NeZero n]

def Complete (Λ : ℝ) (a : Space) : Prop :=
  Full a ∧ Twisted a ∧
  (∀ x ∈ band, r x ≠ 0 → Gaussian.wedge (Ricci.scaled (-Λ)⁻¹ a.chart) x
      Ricci.Values.i e Ricci.Values.k ≠ 0) ∧
  ∀ s : ℝ, s^2=1 → Nonempty (Atlas.Filling a s) ∧
  ∀ d : Atlas.Filling a s, ∀ x ∈ Atlas.dom,
    let B := Ricci.scaled (-Λ)⁻¹ (Ricci.asChart d.field)
    (∀ u : E, ContDiffAt ℝ ∞ (fun p : E × E => d.field p.1 p.2) (x,u)) ∧
    (∀ u : E, B.g x u u = (-Λ)⁻¹ * d.field x u) ∧
    Atlas.Lorentz (d.field x) ∧ Ricci.EinsteinAt Λ B x ∧
    (∀ w : Pair.T, w ≠ 0 → 0 < Pair.metric d.field (Cone.tail x) w) ∧
    (r x = 0 → 0 < (-Λ)⁻¹*Pair.warp d.field (Cone.tail x) ∧
      (∀ u, B.g x T u = (-Λ)⁻¹*Pair.warp d.field (Cone.tail x)*r u) ∧
      B.g x T T = 0 ∧ Ricci.conn B x T T = 0)

theorem complete (hl : Λ < 0) (fa : Full a) (ha : Twisted a) : Complete Λ a := by
  have p := inv_pos.mpr (neg_pos.mpr hl)
  refine ⟨fa,ha,fun _ hx hr => Gaussian.nonstatic fa ha hx hr p,
    fun s hs => ⟨Atlas.make ha hs,?_⟩⟩
  intro d x hx
  obtain ⟨sig,_,sm,n,e⟩ := Ricci.atlas fa ha hs d hx
  exact ⟨d.smooth ha hs hx,fun u => (Ricci.val _ _ _ _ _).trans
    (congrArg ((-Λ)⁻¹ * ·) (Gaussian.square d fa ha hs hx u)),sig,
    Ricci.rescale n sm e hl,Pair.positive_metric d fa ha hs hx,
    fun hr => Gaussian.degenerate d fa ha hs hx hr p⟩

theorem quotient (h : Complete Λ a) (q : (ZMod n)ˣ) :
    CompactSpace (Horizon q) ∧ PathConnectedSpace (Horizon q) ∧ SimplyConnectedSpace S3 ∧
    IsCoveringMap (orbit q) ∧ Function.Surjective (orbit q) ∧
    (∀ y : Horizon q, Nonempty (FundamentalGroup (Horizon q) y ≃* Multiplicative (ZMod n))) ∧
    ContinuousVAdd Torus (Horizon q) ∧
    (∀ t : Torus, (∀ y : Horizon q, t +ᵥ y = y) → t = 0) ∧
    (∀ t, Pair.Preserves a a q q (Spherical.rotation q t)) ∧
    (∀ t, Atlas.Preserves a a q q (Gaussian.flow q t)) ∧
    (∀ y : Spacetime q, ∃ s ψ : ℝ, s^2=1 ∧ y ∈ Atlas.project q s ψ '' Atlas.dom) := by
  obtain ⟨c,p,_,s,k,u,f⟩ := Spherical.topology q
  exact ⟨c,p,s,k,u,f,Spherical.continuous q,Spherical.effective q,
    fun t => (Spherical.rotation_preserves q h.1 h.2.1 t).1,
    Gaussian.killing q h.1 h.2.1, Atlas.surj⟩

def Matches (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) : Prop :=
  m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
    HEq w (if swap u then q⁻¹ else q)

theorem isometries (A : Complete Λ a) (B : Complete Λ b)
    (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (V R : ℝ) :
    ((∃ φ : Horizon q ≃ₜ Horizon w, Pair.Preserves a b q w φ) ↔ Matches a b q w) ∧
    ((∃ φ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a b q w φ) ↔ Matches a b q w) ∧
    ((∃ φ : Throat.Map q w, Throat.Complete φ V R ∧ Throat.AtlasTest a b φ) ↔
      Matches a b q w) :=
  ⟨Pair.classification q w A.1 B.1 A.2.1 B.2.1,Atlas.classification q w A.1 B.1 A.2.1 B.2.1,
    Throat.atlas_classification q w V R A.1 B.1 A.2.1 B.2.1⟩

theorem from_scalar {K : ℝ} {G P Q : ℝ → ℝ} (hl : Λ < 0)
    (h : Model K G P Q) (hk : 0 < K) :
    ∃ om : ℝ → ℝ, om 0 = 0 ∧ Complete Λ (modelSpace h om) := by
  obtain ⟨om,z,fa,ha⟩ := realize h hk
  exact ⟨om,z,complete hl fa ha⟩

theorem from_original {l h : ℝ} {d : OrbitData} (hl : Λ < 0)
    (reg : RegularSphericalData l h d) (vac : VacuumEquations Λ l h d) :
    ∃ f : Norm.Frame Λ l h d, Complete Λ f.space ∧
      (∀ x, ξ x ∈ Ioo l h → ∀ u w, (Ricci.scaled (-Λ)⁻¹ f.space.chart).g
        (f.change x) (D f.change x u) (D f.change x w) = Norm.metric d f.c x u w) ∧
      ∀ (n : ℕ) [NeZero n] (q : (ZMod n)ˣ),
        (∃ μ s : ℝ, EqOn d.gamma (Kerr.G μ s) (Icc l h)) ↔
        ∃ p : Kerr.Horizon, p.Λ = Λ ∧ ∃ φ : Throat.Map q q,
          φ.source.Nonempty ∧ Throat.AtlasTest f.space p.frame.space φ := by
  obtain ⟨f,e⟩ := Kerr.raw hl reg vac
  exact ⟨f,complete hl f.full f.twisted,fun _ hx => Ricci.unnormalized f hx,
    fun n _ q => (e n q).2.2⟩

theorem non_kerr (hl : Λ < 0) :
    ∃ a : Space, Complete Λ a ∧ Witness.IncreasingSecond a ∧
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (q : (ZMod m)ˣ) (w : (ZMod n)ˣ),
    (∀ p : Kerr.Horizon, ¬ ∃ φ : Throat.Map q w, φ.source.Nonempty ∧
      Throat.AtlasTest a p.frame.space φ) ∧
    ((∃ φ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a a q w φ) ↔ m = n ∧ HEq w q) ∧
    ((∃ φ : Horizon q ≃ₜ Horizon w, Pair.Preserves a a q w φ) ↔ m = n ∧ HEq w q) := by
  obtain ⟨a,fa,ha,_,_,e⟩ := Witness.exists_solution
  refine ⟨a,complete hl fa ha,e,fun _ _ _ _ q w => ⟨?_,e.labels fa ha q w⟩⟩
  rintro p ⟨φ,src,iso⟩
  exact e.excludes (u:=1) (by norm_num) (b:=a) (fun _ _ => by simp)
    (Kerr.local_necessary fa ha p src iso)

#print axioms complete
#print axioms quotient
#print axioms isometries
#print axioms from_scalar
#print axioms from_original
#print axioms non_kerr
end PC3461.Resolution
end
