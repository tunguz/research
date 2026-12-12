import CreatedRotate

/- The actual centered smooth atlas with metric and one-form on the
compact horizon of any normalized solution and any lens label. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Created
open Global LensTorus PC3461.Action PC3461.Field Geodesic
attribute [local instance] iD iD' iM iM'

variable {n : ℕ} [NeZero n] {Λ : ℝ} {M : Space}

def filling (ha : Twisted M) {q : (ZMod n)ˣ} (p : Horizon q) :=
  Atlas.resolve ha (center p).sign

def atlas (hl : Λ < 0) (fa : Full M) (ha : Twisted M) (q : (ZMod n)ˣ) :
    MetricAtlas (Horizon q) where
  coord p := (center p).chart
  at_zero p := (center p).zero
  point p := (center p).point
  effective := Spherical.effective q
  g p u := G Λ (filling ha p).field (offset (center p).base u)
  h p u := B (filling ha p).field (offset (center p).base u)
  smooth_g p u hu := (smooth_g _ fa ha (center p).sign Λ ((center p).inside _ hu)).comp u
    (offset_smooth _).contDiffAt
  smooth_h p u hu := (smooth_h _ fa ha (center p).sign ((center p).inside _ hu)).comp u
    (offset_smooth _).contDiffAt
  sym p u hu := symmetric _ fa ha (center p).sign Λ ((center p).inside u hu)
  positive p u hu := positive _ fa ha (center p).sign hl ((center p).inside u hu)
  smooth p r := (center p).moves (center r)
  invariant p r _ _ hu ht := (center p).invariant (center r) hu ht fa ha
    (filling ha p) (filling ha r) Λ

theorem chart_smooth (hl : Λ < 0) (fa : Full M) (ha : Twisted M)
    (q : (ZMod n)ˣ) (p : Horizon q) {u : T} (hu : u ∈ ((atlas hl fa ha q).coord p).source) :
    ContDiffAt ℝ ∞ (potential Λ M q ∘ (atlas hl fa ha q).coord p) u := by
  let j := center p
  let D := filling ha p
  have h := (smooth_F D ha j.sign (j.inside _ hu)).comp u (offset_smooth _).contDiffAt
  apply ((contDiffAt_const (c:=-Λ)).mul h).congr_of_eventuallyEq
  filter_upwards [j.chart.open_source.eventually_mem hu] with y hy
  change potential Λ M q (j.chart y) = _
  rw [j.rep]
  exact (formula q D ha j.sign j.ψ (j.inside y hy)).2

#print axioms atlas
#print axioms chart_smooth
end PC3461.Created
end
