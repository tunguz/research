import AtlasResult

/- Regular horizon data in the normalized volume coordinates.
In particular the determinant here really is one, even when the
adapted angular basis is not a period basis. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Pair
open Global

abbrev T := ℝ × ℝ × ℝ
abbrev L := T →L[ℝ] T
def X : T →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
def Y : T →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
def Z : T →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
def i : T := (1,0,0)
def j : T := (0,1,0)
def k : T := (0,0,1)
def dom : Set T := {x | x.1 ∈ J}
theorem opened : IsOpen dom := isOpen_Ioo.preimage X.continuous

def vol (u v w : T) : ℝ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  v.1 * (w.2.1*u.2.2 - w.2.2*u.2.1) +
  w.1 * (u.2.1*v.2.2 - u.2.2*v.2.1)

def diag (A B C : ℝ) (u v : T) : ℝ :=
  A*u.1*v.1 + B*u.2.1*v.2.1 + C*u.2.2*v.2.2
def shear (w : ℝ) (u : T) : T := (u.1,u.2.1+w*u.2.2,u.2.2)
def gram (a : Space) (x : T) (u v : T) : ℝ :=
  diag (a.G x.1/a.Q x.1) (a.P x.1) (a.Q x.1/(a.G x.1*a.P x.1))
    (shear (a.ω x.1) u) (shear (a.ω x.1) v)
def one (a : Space) (x : T) (u : T) : ℝ :=
  (-deriv a.G x.1*u.1+a.P x.1*(shear (a.ω x.1) u).2.1)/a.G x.1

def det (g : T → T → ℝ) (u v w : T) : ℝ :=
  g u u * (g v v * g w w - g v w * g w v) +
  g u v * (g v w * g w u - g v u * g w w) +
  g u w * (g v u * g w v - g v v * g w u)

private theorem diag_det (A B C : ℝ) (u v w : T) :
    det (diag A B C) u v w = A*B*C*(vol u v w)^2 := by
  unfold det diag vol
  ring

theorem vol_shear (u v w : T) (c : ℝ) :
    vol (shear c u) (shear c v) (shear c w) = vol u v w := by
  simp only [vol,shear]
  ring

variable {a b : Space} {x : T} {f : T → T}

theorem volume (a : Space) (hx : x ∈ dom) (u v w : T) :
    det (gram a x) u v w = (vol u v w)^2 := by
  have hg := a.model.pg _ (Ioo_subset_Icc_self (show x.1 ∈ J from hx))
  have hp := a.model.pp _ (Ioo_subset_Icc_self (show x.1 ∈ J from hx))
  have hq := a.model.pq _ (show x.1 ∈ J from hx)
  change det (diag _ _ _) (shear _ u) (shear _ v) (shear _ w) = _
  rw [diag_det,vol_shear]
  field_simp

abbrev D (f : T → T) := fderiv ℝ f

def MetricEq (a b : Space) (f : T → T) (x : T) : Prop :=
  ∀ u v, gram a x u v = gram b (f x) (D f x u) (D f x v)

def jac (f : T → T) (x : T) := vol (D f x i) (D f x j) (D f x k)

theorem MetricEq.jacobian (h : MetricEq a b f x) (hx : x ∈ dom) (hf : f x ∈ dom) :
    jac f x ^ 2 = 1 := by
  have e := volume a hx i j k
  unfold det at e
  unfold MetricEq at h
  simp only [h] at e
  exact (volume b hf (D f x i) (D f x j) (D f x k)).symm.trans (e.trans (by norm_num [vol,i,j,k]))

theorem dual (a : Space) (hx : x ∈ dom) {u z : T}
    (eq : ∀ p, gram a x u p = gram a x z p) : u = z := by
  have hg := a.model.pg _ (Ioo_subset_Icc_self (show x.1 ∈ J from hx))
  have hp := a.model.pp _ (Ioo_subset_Icc_self (show x.1 ∈ J from hx))
  have hq := a.model.pq _ (show x.1 ∈ J from hx)
  have dx : u.1=z.1 := by
    apply mul_left_cancel₀ (div_pos hg hq).ne'
    simpa [gram,diag,shear,i] using eq i
  have dy : u.2.1+a.ω x.1*u.2.2=z.2.1+a.ω x.1*z.2.2 := by
    apply mul_left_cancel₀ hp.ne'
    simpa [gram,diag,shear,j] using eq j
  have dz : u.2.2=z.2.2 := by
    apply mul_left_cancel₀ (div_pos hq (mul_pos hg hp)).ne'
    simpa [gram,diag,shear,k,dy] using eq k
  rw [dz,add_left_inj] at dy
  exact Prod.ext dx (Prod.ext dy dz)

theorem MetricEq.bij (h : MetricEq a b f x) (hx : x ∈ dom) : Function.Bijective (D f x) := by
  have inj : Function.Injective (D f x) := by
    intro u w e
    exact dual a hx (fun p => by rw [h,h,e])
  exact ⟨inj,LinearMap.surjective_of_injective (f := (D f x).toLinearMap) inj⟩

#print axioms volume
#print axioms MetricEq.jacobian
#print axioms dual
#print axioms MetricEq.bij
end PC3461.Pair
end
