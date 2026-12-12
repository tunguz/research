import MatchCover

/- Countably many analytic scalar tests for the negative cosmological
constant. The chart and the position are discrete indices. The three
arguments of each test are g,p,K and the first slope is fixed to one. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open Negative

def charts : ℕ → Reader := cover.choose

abbrev Index := ℕ × ℚ

def domain (i : Index) : Set Triple := (charts i.1).domain i.2
def residual (i : Index) := (charts i.1).residual i.2
def oppositeData (i : Index) := (charts i.1).output i.2

theorem analytic (i : Index) :
    IsOpen (domain i) ∧ AnalyticOnNhd ℝ (residual i) (domain i) ∧
    AnalyticOnNhd ℝ (oppositeData i) (domain i) :=
  ⟨Reader.domain_open _ _,Reader.residual_analytic _ _,Reader.output_analytic _ _⟩

theorem opposite (g p K : ℝ) (b : ℝ × ℝ) :
    Opposite K (g,p) b ↔
      ∃ i, (g,p,K) ∈ domain i ∧ residual i (g,p,K)=0 ∧ oppositeData i (g,p,K)=b := by
  constructor
  · rintro ⟨k,r,G,P,Q,h,s,e,j⟩
    have u := both (a:=input (g,p,K)) h (congrArg Prod.fst e) (congrArg Prod.snd e) rfl s
    obtain ⟨n,l⟩ := cover.choose_spec _ u.1
    obtain ⟨x,m,d,o⟩ := Reader.rational (a:=(g,p,K)) k rfl u.2 h.ordered l
    exact ⟨(n,x),m,d,o.trans j⟩
  rintro ⟨i,m,d,rfl⟩
  exact Reader.accept (d:=charts i.1) (x:=i.2) (a:=(g,p,K)) m d

/-- No matching test with a spurious zero can occur and every complete
trajectory passes at least one test, even with only one-sided endpoint
smoothness assumed in the boundary problem. -/
theorem admissible (g p K : ℝ) :
    Admissible g p K ↔ ∃ i, (g,p,K) ∈ domain i ∧ residual i (g,p,K)=0 := by
  constructor
  · intro h
    obtain ⟨b,u,_⟩ := (opposite_iff (K:=K) (g,p)).mp h
    obtain ⟨i,m,d,_⟩ := (opposite g p K b).mp u
    exact ⟨i,m,d⟩
  rintro ⟨i,m,d⟩
  obtain ⟨k,r,G,P,Q,h,s,e,_⟩ := (opposite g p K _).mpr ⟨i,m,d,rfl⟩
  exact ⟨k,r,G,P,Q,h,congrArg Prod.fst e,congrArg Prod.snd e,s⟩

theorem scalar_test :
    (∀ i, IsOpen (domain i) ∧ AnalyticOnNhd ℝ (residual i) (domain i) ∧
      AnalyticOnNhd ℝ (oppositeData i) (domain i)) ∧
    (∀ g p K, Admissible g p K ↔ ∃ i, (g,p,K) ∈ domain i ∧ residual i (g,p,K)=0) ∧
    ∀ g p K b, Opposite K (g,p) b ↔ ∃ i, (g,p,K) ∈ domain i ∧
      residual i (g,p,K)=0 ∧ oppositeData i (g,p,K)=b :=
  ⟨analytic,admissible,opposite⟩

#print axioms scalar_test
end PC3461.Match
end
