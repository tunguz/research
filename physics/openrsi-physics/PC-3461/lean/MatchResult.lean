import MatchMeasured

/- Global and local versions of analytic scalar matching. The countable
index is a right-axis reader together with a rational interior section.
Both images and domains are expressed in the original three parameters.
No compactness or spectral assumptions enter the local statement. -/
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

/-- Near any admissible triple, *one* residual detects every complete
solution. The same chart recovers the volume length, opposite endpoint
values and inward slope for all nearby solutions. -/
theorem neighborhood (g p K : ℝ) (h : Admissible g p K) :
    ∃ (i : Index) (U : Set Triple), IsOpen U ∧ (g,p,K) ∈ U ∧ U ⊆ domain i ∧
      ∀ z ∈ U, (Admissible z.1 z.2.1 z.2.2 ↔ residual i z=0) ∧
        (∀ b, Opposite z.2.2 (z.1,z.2.1) b ↔ residual i z=0 ∧ oppositeData i z=b) ∧
        Decodes i z := by
  obtain ⟨i,t⟩ := Local.refined (a:=(g,p,K)) h
  obtain ⟨U,u,o,v⟩ := _root_.mem_nhds_iff.mp t
  exact ⟨i,U,o,v,fun _ y => (u y).1.1,fun _ y => ⟨(u y).1.2.1,(u y).1.2.2,(u y).2⟩⟩

/-- Countably many open analytic tests, exact local agreement with a
single test at each admitted point, and local closedness of the full
admissible set. -/
theorem classification :
    (∀ i, IsOpen (domain i) ∧ AnalyticOnNhd ℝ (residual i) (domain i) ∧
      AnalyticOnNhd ℝ (oppositeData i) (domain i) ∧ AnalyticOnNhd ℝ (length i) (domain i) ∧
      AnalyticOnNhd ℝ (slope i) (domain i)) ∧
    (∀ g p K, Admissible g p K ↔ ∃ i, (g,p,K) ∈ domain i ∧ residual i (g,p,K)=0) ∧
    (∀ g p K b, Opposite K (g,p) b ↔ ∃ i, (g,p,K) ∈ domain i ∧
      residual i (g,p,K)=0 ∧ oppositeData i (g,p,K)=b) ∧
    (∀ a ∈ roots, ∃ i, ∀ᶠ z in 𝓝 a, Exact i z ∧ Decodes i z) ∧
    IsLocallyClosed roots :=
  ⟨fun i => ⟨(analytic i).1,(analytic i).2.1,(analytic i).2.2,measurements i⟩,
   admissible,opposite,fun _ h => Local.refined h,locally_closed⟩

#print axioms neighborhood
#print axioms classification
end PC3461.Match
end
