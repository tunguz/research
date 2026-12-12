import RicciScale

/- Covariance of the full five-dimensional Einstein equation for
any two nonsingular charts related by a C³ local isometry. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Ricci
open AdSGeometry

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2600000
open AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] Ricci.i₁ Ricci.i₁' Ricci.i₂ Ricci.i₂'

variable {a b : Chart} {f : E → E} {x : E} {Λ : ℝ}

theorem Pull.tensor (h : Pull a b f x)
    (sx : Smooth a x) (nx : Nonsingular a x) (sb : Smooth b (f x))
    (nb : Nonsingular b (f x)) (s : ∀ᶠ y in 𝓝 (f x), ∀ i j, b.g y i j=b.g y j i) :
    ∀ i j k l, R a x i j k l = R b (f x) (D f x i) (D f x j) (D f x k) (D f x l) := by
  obtain ⟨u,sub,op,hx⟩ := mem_nhds_iff.mp s
  obtain ⟨t,t'⟩ := AdSThird.sym h.smooth
  have nd (v : E) (e : ∀ z, b.g (f x) v z=0) : v=0 :=
    nb.ext (by intro z; simp [e])
  exact AdSChange.natural (H:=fun i j => D₂ f x i j) (T:=AdSThird.T f x)
    (formula sx nx) (formula sb nb) s.self_of_nhds nd h.bij.2 h.met.self_of_nhds
    (h.smooth.isSymmSndFDerivAt (by norm_num)) t t'
    (sym_d op hx fun _ hy => sub hy) (first h sb) (second h sb)

theorem Pull.covariance (h : Pull a b f x)
    (sx : Smooth a x) (nx : Nonsingular a x) (sb : Smooth b (f x))
    (nb : Nonsingular b (f x)) (s : ∀ᶠ y in 𝓝 (f x), ∀ i j, b.g y i j=b.g y j i)
    (e : EinsteinAt Λ b (f x)) : EinsteinAt Λ a x := by
  have met := h.met.self_of_nhds
  refine ⟨⟨_,_,nx.dual⟩,?_⟩
  intro p q d u w
  have t : Dual (b.g (f x)) (D f x ∘ p) (D f x ∘ q) := by
    intro z
    obtain ⟨v,rfl⟩ := h.bij.2 z
    simpa only [map_sum,map_smul,met,Function.comp_apply] using congrArg (D f x) (d v)
  simp only [contraction,h.tensor sx nx sb nb s,met]
  exact e.2 _ _ t _ _

#print axioms Pull.tensor
#print axioms Pull.covariance
end PC3461.Ricci
end
