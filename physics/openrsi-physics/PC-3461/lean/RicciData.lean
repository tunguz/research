import RicciCore

/- Coframe at a single point. Coordinates of the constant test vectors
are frozen here. The velocity of r is restored in the derivative terms. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global

def frame (r₀ om : ℝ) (u : E) : E :=
  (v u,r u - r₀^2*v u/2,ξ u,θ u + om*η u + r₀*v u,η u)

def back (r₀ om : ℝ) (u : E) : E :=
  (v u,r u + r₀^2*v u/2,ξ u,θ u - r₀*v u - om*η u,η u)

theorem frame_back (r₀ om : ℝ) (u : E) : frame r₀ om (back r₀ om u) = u := by
  apply coords <;> simp [frame,back,v,r,ξ,θ,η]

theorem frame_inj (r₀ om : ℝ) : Function.Injective (frame r₀ om) := by
  apply Function.LeftInverse.injective (g:=back r₀ om)
  intro u
  apply coords <;> simp [frame,back,v,r,ξ,θ,η]

theorem frame_add (r₀ om : ℝ) (u w : E) :
    frame r₀ om (u+w) = frame r₀ om u + frame r₀ om w := by
  ext <;> simp [frame] <;> ring

theorem frame_smul (r₀ om z : ℝ) (u : E) :
    frame r₀ om (z • u) = z • frame r₀ om u := by
  ext <;> simp [frame] <;> ring

/-- The functions g, a, p and b are G, G/Q, P and Q/(G P).
The first and second radial derivatives have suffixes 1 and 2.
Here t is om' and R is the base coordinate r. -/
structure Values where
  g : ℝ
  a : ℝ
  p : ℝ
  b : ℝ
  g1 : ℝ
  a1 : ℝ
  p1 : ℝ
  b1 : ℝ
  g2 : ℝ
  a2 : ℝ
  p2 : ℝ
  b2 : ℝ
  t : ℝ
  t1 : ℝ
  R : ℝ

def base (u w : E) := v u*r w + r u*v w
def mixed (u w : E) := θ u*η w + η u*θ w
def cross (u w : E) := θ u*v w + v u*θ w
def slope (u w : E) := η u*v w + v u*η w
def entry (g a p b : ℝ) (u w : E) :=
  g*base u w + a*ξ u*ξ w + p*θ u*θ w + b*η u*η w

namespace Values
variable (j : Values)

def metric := entry j.g j.a j.p j.b

def dr (y : E) := r y + j.R^2*v y/2

def first (d u w : E) :=
  ξ d * (entry j.g1 j.a1 j.p1 j.b1 u w + j.p*j.t*mixed u w) +
    j.dr d * (-2*j.g*j.R*v u*v w+j.p*cross u w)

def second (d l u w : E) :=
  ξ d*ξ l*(entry j.g2 j.a2 j.p2 j.b2 u w + (2*j.p1*j.t+j.p*j.t1)*mixed u w +
    2*j.p*j.t^2*η u*η w) +
  (ξ d*j.dr l+j.dr d*ξ l)*(-2*j.g1*j.R*v u*v w+j.p1*cross u w+j.p*j.t*slope u w) +
  j.dr d*j.dr l*(2*(j.p-j.g)*v u*v w)

def C (l n z : E) := (j.first l n z + j.first n l z - j.first z l n) / 2

def i : E := (0,0,1,0,0)
def k : E := (0,0,0,0,1)

def inversePair (l n u w : E) :=
  (j.C l n T*j.C u w M + j.C l n M*j.C u w T)/j.g +
  j.C l n i*j.C u w i/j.a + j.C l n e*j.C u w e/j.p + j.C l n k*j.C u w k/j.b

def four (l n u w : E) :=
  (j.second u n l w + j.second w l n u - j.second w n l u - j.second u l n w)/2 +
    j.inversePair l w n u - j.inversePair l u n w

def trace (u w : E) :=
  (j.four T u M w + j.four M u T w)/j.g +
  j.four i u i w/j.a + j.four e u e w/j.p + j.four k u k w/j.b

end Values

structure Jets (a : Chart) (x : E) (j : Values) (om : ℝ) : Prop where
  pg : 0 < j.g
  pa : 0 < j.a
  pp : 0 < j.p
  pb : 0 < j.b
  g : ∀ u w, a.g x u w = j.metric (frame j.R om u) (frame j.R om w)
  d : ∀ p u w, dg a x p u w =
    j.first (frame j.R om p) (frame j.R om u) (frame j.R om w)
  dd : ∀ p q u w, ddg a x p q u w =
    j.second (frame j.R om p) (frame j.R om q) (frame j.R om u) (frame j.R om w)

#print axioms frame_inj
#print axioms frame_back
end PC3461.Ricci
end
