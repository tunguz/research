import Magnetization.SpinLaws
import Ising.Shared.Lattice.SiteFields.Definitions

/-! # Complementing the minus-spin set reverses the field -/

namespace Magnetization.SpinGraph
open Ising3D Finset

variable {V : Type} [DecidableEq V]

theorem boltz_neg (E : Finset (V × V)) (K h : ℝ) (A s : Finset V) :
    boltz E K (-h) A s = boltz E K h A (A \ s) := by
  have he (e : V × V) (he : e ∈ edges E A) : pair (A \ s) e = pair s e := by
    obtain ⟨hi, hj⟩ := (mem_filter.mp he).2
    rw [pair, siteField_spin_sdiff A s hi, siteField_spin_sdiff A s hj, neg_mul_neg, pair]
  rw [boltz, boltz, sum_congr rfl he,
    sum_congr rfl (fun i hi => siteField_spin_sdiff A s hi), sum_neg_distrib, mul_neg, neg_mul]

theorem part_neg (E : Finset (V × V)) (K h : ℝ) (A : Finset V) :
    part E K (-h) A = part E K h A := by
  unfold part
  refine sum_nbij' (fun s => A \ s) (fun s => A \ s)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs))
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)) (fun s _ => boltz_neg E K h A s)

theorem marg_neg (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) (ht : T ⊆ A)
    (hu : u ⊆ T) : marg E K (-h) A T u = marg E K h A T (T \ u) := by
  unfold marg
  refine sum_nbij' (fun s => A \ s) (fun s => A \ s)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs))
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)) ?_
  intro s _
  have he : (A \ s) ∩ T = T \ (s ∩ T) := by
    ext i
    have hi : i ∈ T → i ∈ A := fun h => ht h
    simp only [mem_sdiff, mem_inter]
    tauto
  have hc : s ∩ T = u ↔ (A \ s) ∩ T = T \ u := by
    rw [he]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have hh := congrArg (fun v => T \ v) h
    simpa only [Finset.sdiff_sdiff_eq_self inter_subset_right, Finset.sdiff_sdiff_eq_self hu] using hh
  rw [boltz_neg]
  exact if_congr hc rfl rfl

theorem law_neg (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) (ht : T ⊆ A)
    (hu : u ⊆ T) : law E K (-h) A T u = law E K h A T (T \ u) := by
  rw [law, marg_neg E K h A T u ht hu, part_neg, law]

end Magnetization.SpinGraph
