import LensBoost

/- A spacetime isometry in adapted coordinates on a regular orbit chart.
The arguments hold for all signs of the base curvature. Neither the
vertical nor horizontal behavior of the differential is prescribed. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSGeometry
open LensBoost

abbrev E := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Metric := E →ₗ[ℝ] E →ₗ[ℝ] ℝ
def v : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
def r : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
def V : Submodule ℝ E where
  carrier := {u | v u = 0 ∧ r u = 0}
  add_mem' := by rintro x y ⟨vx,rx⟩ ⟨vy,ry⟩; exact ⟨by simp [vx,vy], by simp [rx,ry]⟩
  zero_mem' := ⟨map_zero v, map_zero r⟩
  smul_mem' := by rintro a x ⟨vx,rx⟩; exact ⟨by simp [vx], by simp [rx]⟩

theorem memV {x : E} : x ∈ V ↔ v x = 0 ∧ r x = 0 := Iff.rfl

def T : E := (1,0,0,0,0)
def M : E := (0,1,0,0,0)
def e : E := (0,0,0,1,0)
def L (x : E) : E := T - r x • e
theorem eV : e ∈ V := ⟨rfl,rfl⟩
@[simp] theorem vL (x : E) : v (L x) = 1 := by simp [L,show v T = 1 from rfl,show v e = 0 from rfl]
@[simp] theorem rL (x : E) : r (L x) = 0 := by simp [L,show r T = 0 from rfl,show r e = 0 from rfl]
@[simp] theorem vM : v M = 0 := rfl
@[simp] theorem rM : r M = 1 := rfl

/-- Here L = ∂v − r e and M = ∂r. These entries of g are exactly the
horizontal block G (2 dv dr − c r² dv²) and its orthogonality to V. -/
structure Chart where
  g : E → Metric
  G : E → ℝ
  c : ℝ

structure Regular (a : Chart) (x : E) : Prop where
  pos : 0 < a.G x
  diff : DifferentiableAt ℝ a.G x
  vp : ∀ u ∈ V, u ≠ 0 → 0 < a.g x u u
  l : ∀ u ∈ V, a.g x (L x) u = 0
  m : ∀ u ∈ V, a.g x M u = 0
  ll : a.g x (L x) (L x) = -(a.c * (r x)^2) * a.G x
  lm : a.g x (L x) M = a.G x
  ml : a.g x M (L x) = a.G x
  mm : a.g x M M = 0

abbrev D (f : E → E) := fderiv ℝ f
abbrev D₂ (f : E → E) := fderiv ℝ (D f)

structure Isometry (a b : Chart) (s : Set E) (f : E → E) : Prop where
  dom : IsOpen s
  src : ∀ x ∈ s, Regular a x
  tgt : ∀ x ∈ s, Regular b (f x)
  smooth : ∀ x ∈ s, ContDiffAt ℝ 2 f x
  bij : ∀ x ∈ s, Function.Bijective (D f x)
  met : ∀ x ∈ s, ∀ u w, a.g x u w = b.g (f x) (D f x u) (D f x w)

/-- At each point of the dense regular set the source has a nonzero
mixed curvature block. The isometry intertwines the curvature tensors.
No compatibility of the differential with the null frames is assumed. -/
def Boosts (a b : Chart) (f : E → E) (x : E) : Prop :=
  ∃ (l n l' n' : E) (B C : Module.End ℝ E) (R R' : Tensor4 E),
    Frame (a.g x) V l n B ∧ Frame (b.g (f x)) V l' n' C ∧
    Curvature R ∧ Preserves R B ∧ Preserves R' C ∧
    (∃ z ∈ V, ∃ u ∈ V, R l n z u ≠ 0) ∧
    ∀ u w p q, R u w p q = R' (D f x u) (D f x w) (D f x p) (D f x q)

variable {a b : Chart} {s : Set E} {f : E → E} {x : E}

theorem Isometry.d2 (h : Isometry a b s f) (hx : x ∈ s) :
    DifferentiableAt ℝ (D f) x :=
  ((h.smooth x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem Isometry.symm (h : Isometry a b s f) (hx : x ∈ s) (u w : E) :
    D₂ f x u w = D₂ f x w u :=
  (h.smooth x hx).isSymmSndFDerivAt (by simp) u w

structure LeafIso (a b : Chart) (s : Set E) (f : E → E) : Prop extends Isometry a b s f where
  vert : ∀ x ∈ s, ∀ u ∈ V, D f x u ∈ V

/-- Null-rotation exclusion and continuity give leaf preservation
even at exceptional points where the skew curvature block vanishes. -/
theorem of_dense (h : Isometry a b s f) (dense : s ⊆ closure {y ∈ s | Boosts a b f y}) :
    LeafIso a b s f := by
  refine ⟨h, ?_⟩
  intro x hx u hu
  let A := {y ∈ s | Boosts a b f y}
  have mem (y : E) (hy : y ∈ A) : D f y u ∈ V := by
    obtain ⟨hy,l,n,l',n',B,C,R,R',fr,fr',hr,hB,hC,ht,hR⟩ := hy
    let φ := LinearEquiv.ofBijective (D f y).toLinearMap (h.bij y hy)
    exact (vertical_iff fr fr' hr hB hC ht φ (h.met y hy) hR u).mpr hu
  have cd : ContinuousOn (fun y => D f y u) s :=
    fun y hy => ((h.d2 hy).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have sub : A ⊆ s := fun _ hy => hy.1
  have eq {p : E →L[ℝ] ℝ} (hp : ∀ y ∈ A, p (D f y u) = 0) : p (D f x u) = 0 := by
    have he : EqOn (fun y => p (D f y u)) (fun _ => (0:ℝ)) A := fun y hy => hp y hy
    exact he.of_subset_closure (p.continuous.comp_continuousOn cd)
      continuousOn_const sub dense hx
  exact ⟨eq (fun y hy => (memV.mp (mem y hy)).1), eq (fun y hy => (memV.mp (mem y hy)).2)⟩

theorem LeafIso.onto (h : LeafIso a b s f) (hx : x ∈ s) (w : E) (hw : w ∈ V) :
    ∃ u ∈ V, D f x u = w := by
  let φ := LinearEquiv.ofBijective (D f x).toLinearMap (h.bij x hx)
  have hm : V.map φ.toLinearMap ≤ V := by
    rintro _ ⟨u,hu,rfl⟩
    exact h.vert x hx u hu
  have he := Submodule.eq_of_le_of_finrank_le hm (φ.finrank_map_eq V).ge
  exact show w ∈ V.map φ.toLinearMap from he.symm ▸ hw

def hor (x u : E) := v u • L x + r u • M

private theorem orthogonal (reg : Regular a x) (u : E) (h : ∀ w ∈ V, a.g x u w = 0) :
    u = hor x u := by
  have hv : u-hor x u ∈ V := by simp [memV, hor]
  by_contra hn
  have hp := reg.vp _ hv (sub_ne_zero.mpr hn)
  have eq : a.g x (u-hor x u) (u-hor x u) = 0 := by
    have hz (w : E) (hw : w ∈ V) : a.g x (hor x u) w = 0 := by
      simp [hor, reg.l w hw, reg.m w hw]
    rw [map_sub (a.g x), LinearMap.sub_apply, h _ hv, hz _ hv, sub_zero]
  exact hp.ne' eq

theorem LeafIso.horizontal (h : LeafIso a b s f) (hx : x ∈ s) (u : E)
    (hu : ∀ w ∈ V, a.g x u w = 0) : D f x u = hor (f x) (D f x u) := by
  apply orthogonal (h.tgt x hx)
  intro w hw
  obtain ⟨z,hz,rfl⟩ := h.onto hx w hw
  exact (h.met x hx u z).symm.trans (hu z hz)

#print axioms of_dense
#print axioms LeafIso.onto
#print axioms LeafIso.horizontal
end PC3461.AdSGeometry
end
