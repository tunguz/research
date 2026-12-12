import AtlasSignature
import AtlasChange
import GlobalGroup

/- Equality of metric squares in arbitrary coordinates at common
regular points. The proof allows changes in the chosen deck sheet. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

variable {a b : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    {s ψ t χ : ℝ} {x : E} {f g : E → E} {φ : Spacetime q → Spacetime w}

theorem transfer (fb : Full b) (hb : Twisted b)
    (iso : Overlap a b (projection a q) (projection b w) φ)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (hf : f x ∈ band) (hg : g x ∈ band)
    (e : ∀ᶠ y in 𝓝 x, projection b w (g y) = φ (projection a q (f y))) (u : E) :
    a.chart.g (f x) (D f x u) (D f x u) = b.chart.g (g x) (D g x u) (D g x u) := by
  obtain ⟨S,k,hit,hk,eq⟩ := iso _ hf ⟨_,hg,e.self_of_nhds⟩
  have dk := (hk.df hit).comp x df
  have hh := hk.right _ hit
  have ne : ∀ᶠ y in 𝓝 x, projection b w (g y) = projection b w ((k ∘ f) y) := by
    filter_upwards [e,df.continuousAt.eventually (hk.dom.eventually_mem hit)] with y ey hy
    exact ey.trans (eq _ hy).symm
  obtain ⟨l,_,et⟩ := transition hb dg.continuousAt dk.continuousAt hg hh ne
  have de : D g x = (D k (f x)).comp (D f x) := et.fderiv_eq.trans
    (((hk.df hit).hasFDerivAt.comp x df.hasFDerivAt).add_const (turn l)).fderiv
  rw [hk.met _ hit,et.self_of_nhds,de]
  exact (translation fb hh l _ _).symm

theorem Represents.regular (A : Filling a s) (B : Filling b t)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : Overlap a b (projection a q) (projection b w) φ)
    (hs : s^2=1) (ht : t^2=1) (hx : x ∈ dom) (hf : f x ∈ dom)
    (p : 0 < Disk.t (plane x)) (l : 0 < Disk.t (plane (f x)))
    (df : DifferentiableAt ℝ f x) (h : Represents q w φ s ψ t χ f x) (u : E) :
    A.field x u = B.field (f x) (D f x u) := by
  have ca := Disk.slit p
  have cb := Disk.slit l
  have da := (reg_smooth a s ψ ca).differentiableAt (by simp)
  have db := (reg_smooth b t χ cb).differentiableAt (by simp)
  have e := transfer fb hb iso da (db.comp x df) (reg_band a hs _ ψ hx p)
    (reg_band b ht _ χ hf l) (by
      filter_upwards [h,opened.eventually_mem hx,df.continuousAt.eventually (opened.eventually_mem hf)]
        with y hy hz hy'
      rw [Function.comp_apply,rep ha hs _ _ _ hz,rep hb ht _ _ _ hy']
      exact hy) u
  rw [A.regular fa hs ψ hx p ca,B.regular fb ht χ hf l cb]
  unfold D at *
  rw [fderiv_comp _ db df] at e
  exact e

theorem wrap_pull (A : Filling a s) (fa : Full a) (ha : Twisted a) (hs : s^2=1)
    (hx : x ∈ band) (h : ang a x ∈ Disk.range s ψ) (u : E) :
    a.chart.g x u u = A.field (wrap a s ψ x) (D (wrap a s ψ) x u) := by
  let q : (ZMod 1)ˣ := 1
  obtain ⟨hw,ew⟩ := wrap_rep q h
  have p := (interior ha q hs ψ hw).mp ⟨x,hx,ew.symm⟩
  have hc := Disk.slit p
  have dw := (wrap_smooth hx h).differentiableAt (by simp)
  have dr := (reg_smooth a s ψ hc).differentiableAt (by simp)
  have e := transfer fa ha (Global.identity fa ha q) (differentiableAt_id (𝕜 := ℝ))
    (dr.comp x dw) hx (reg_band a hs _ ψ hw p) (by
      filter_upwards [wrap_near q hx h] with y hy
      rw [Function.comp_apply,rep ha hs _ _ _ hy.1]
      exact hy.2) u
  rw [A.regular fa hs ψ hw p hc]
  unfold D at *
  rw [fderiv_comp _ dr dw,fderiv_id] at e
  exact e

#print axioms transfer
#print axioms Represents.regular
#print axioms wrap_pull
end PC3461.Atlas
end
