import Turns.ReversalFirstPhase
import Turns.ReversalFirstPrecision
import Turns.CycleTraceTop
import Turns.CycleTraceLowHigh
import Turns.CycleTraceSelection

/-!
# The selected uniform trace agrees with the cyclic trace

Once all higher terms are removed, slow visits at minimum weight occur
in isolated two-edge excursions. In the cyclic trace, each contributes
a negative sign. Substituting -η compensates exactly. Conversely, the
same-axis state changes that are absent in the cyclic trace have positive
extra count, so they never supply missing leading terms.
-/

noncomputable section
namespace Turns.ReversalFirst

open Finset
open Leading.TraceWord hiding selectedSum
open Leading (TraceIndex)

variable {F : Type*} [NormedField F] {k n : ℕ} {w : TraceIndex}

theorem noExtra_components (h : ¬ extra w) :
    w.degree = 0 ∧ w.count₃ = 0 ∧ w.count₄ = 0 ∧ count₁ w = 0 ∧ count₂ w = 0 ∧
      w.countξ = pairs w ∧ w.countη = pairs w := by
  have h₁ : count₁ w + countξ w = w.countξ := card_filter_add_card_filter_not _
  have h₂ : count₂ w + countη w = w.countη := card_filter_add_card_filter_not _
  unfold extra extraCount pairs at h
  unfold pairs
  omega

theorem noExtra_cyclic (h : ¬ extra w) : ¬ w.extra := by
  obtain ⟨hd,h₃,h₄,_⟩ := noExtra_components h
  simp [TraceIndex.extra,hd,h₃,h₄]

theorem noExtra_weight (h : ¬ extra w) : weight w = #w.active := by
  rw [weight, ← w.weight, (noExtra_components h).2.2.2.2.2.1]

theorem noExtra_product (h : ¬ extra w) (x : Parameters F) :
    traceProduct w x = x.α ^ w.countα * x.κ ^ w.countξ * x.γ ^ w.countγ := by
  obtain ⟨hd,h₃,h₄,h₁,h₂,hξ,hη⟩ := noExtra_components h
  have hx : countξ w = pairs w := by
    have hx' : count₁ w + countξ w = w.countξ := card_filter_add_card_filter_not _
    omega
  have hy : countη w = pairs w := by
    have hy' : count₂ w + countη w = w.countη := card_filter_add_card_filter_not _
    omega
  simp [traceProduct_eq, residual, hd, h₃, h₄, h₁, h₂, hx, hy, hξ]

def signed (x : Parameters F) : Leading.Parameters F :=
  ⟨x.α,x.γ,x.ξ,-x.η,x.u₃,x.u₄,x.δ⟩

theorem signed_kappa (x : Parameters F) : (signed x).κ = x.κ := by
  simp [signed, Leading.Parameters.κ, Parameters.κ]

/-- Same-axis changes disappear in the signed model, so they cannot
produce an extra selected term there. -/
private theorem signed_no_extra {x : Leading.Parameters F}
    (h : ¬ w.extra) (hp : w.traceProduct x ≠ 0) :
    ¬ extra w := by
  have hn (i : Fin w.len) : w.turnSign F i ≠ 0 := by
    intro hi
    apply hp
    rw [w.traceProduct_eq, prod_eq_zero (mem_univ i) hi, zero_mul]
  have ne (i : Fin w.len) (ht : ¬ (i ∈ w.active ↔ i ∈ w.before)) :
      w.axis i ≠ w.axis (w.next i) := by
    intro he
    apply hn i
    rw [TraceIndex.turnSign, ite_eq_right ht, he]
    generalize w.axis (w.next i) = j
    fin_cases j <;> simp [CyclicAlgebra.K]
  have h₁ : count₁ w = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hh
    exact ne i (fun t => hb (t.mp ha)) he
  have h₂ : count₂ w = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hh
    exact ne i (fun t => ha (t.mpr hb)) he
  have hx : count₁ w + countξ w = w.countξ := card_filter_add_card_filter_not _
  have hy : count₂ w + countη w = w.countξ := by
    rw [show w.countξ = #(w.before \ w.active) from Leading.xi_eta_counts w.active w.next]
    exact card_filter_add_card_filter_not _
  simp only [TraceIndex.extra, not_or, ne_eq, not_not] at h
  unfold extra extraCount pairs
  omega

private theorem to_before (w : TraceIndex) (i : Fin w.len) (h : w.next i ∈ w.active) :
    i ∈ w.before := mem_filter.mpr ⟨mem_univ i, h⟩

/-- At minimum weight the active vertices are all on the starting axis.
A slow visit must be isolated and cannot use that same axis. -/
private theorem low_valid (w : Rooted n)
    (he : ¬ extra (mkIndex w.val 0)) (ha : (active w.val).card = k + 1)
    (hp : k ≤ pole w.val) (hr : (w.val 0).isLeft) : Leading.Low.Valid k w.val := by
  have hfirst := (Leading.Low.mem_active w.val 0).mpr hr
  have hall (i : Fin (n+1)) (hi : i ∈ active w.val) : w.val i = .inl 0 := by
    have hh := Leading.leastWeight_constant (w := Leading.activeWord (active w.val)
      (axis ∘ w.val)) hp ha ((active w.val).equivFin ⟨i,hi⟩)
        ((active w.val).equivFin ⟨0,hfirst⟩)
    have hz : axis (w.val i) = 0 := by simpa [Leading.activeWord, w.property] using hh
    rw [Leading.Low.mem_active] at hi
    cases hwi : w.val i with
    | inl j => rw [hwi] at hz; exact congrArg Sum.inl hz
    | inr j => simp [hwi] at hi
  have hiso := Leading.Low.isolated_of_no_extra (noExtra_cyclic he)
  refine ⟨hall 0 hfirst, ha, ?_, hiso⟩
  intro i
  by_cases hi : i ∈ active w.val
  · exact Or.inl (hall i hi)
  have hnext := (hiso i).resolve_left hi
  right
  cases hwi : w.val i with
  | inl j => simp [Leading.Low.mem_active, hwi] at hi
  | inr j =>
    refine ⟨j, rfl, ?_⟩
    intro hj
    have ht : i ∈ (mkIndex w.val 0).before := to_before _ _ hnext
    have heq : axis (w.val i) = axis (w.val (i+1)) := by
      rw [hwi, hj, hall _ hnext]
      rfl
    have hpos : 0 < count₂ (mkIndex w.val 0) :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht, hi⟩, heq⟩⟩
    exact hpos.ne' (noExtra_components he).2.2.2.2.1

private theorem low_equal (x : Parameters F) (w : Rooted n)
    (he : ¬ extra (mkIndex w.val 0)) (hv : Leading.Low.Valid k w.val) :
    traceProduct (mkIndex w.val 0) x = (mkIndex w.val 0).traceProduct (signed x) := by
  have hξ : (mkIndex w.val 0).countξ = (active w.val)ᶜ.card := by
    rw [TraceIndex.countξ, TraceIndex.before, Leading.xi_eta_counts]
    change #(Leading.beforeActive (active w.val) (Equiv.addRight 1) \ active w.val) = _
    congr 1
    ext i
    rw [mem_sdiff, mem_compl]
    exact ⟨And.right, fun hi => ⟨to_before (mkIndex w.val 0) i ((hv.2.2.2 i).resolve_left hi), hi⟩⟩
  have hw := (mkIndex w.val 0).weight
  have hg : (mkIndex w.val 0).countγ = 0 :=
    Leading.leastWeight_noGamma (active w.val) (Equiv.addRight 1)
      (axis ∘ w.val) hv.pole_eq.ge hv.2.1
  rw [hg, add_zero, hξ] at hw
  change _ = (active w.val).card at hw
  rw [hv.2.1] at hw
  have ha : (mkIndex w.val 0).countα = k+1 - (active w.val)ᶜ.card := by omega
  rw [noExtra_product he, hv.traceProduct, ha, hξ, hg, signed_kappa, pow_zero, mul_one]
  rfl

private theorem product_equal (x : Parameters F) (w : Rooted n)
    (he : ¬ extra (mkIndex w.val 0))
    (hr : removed k ((mkIndex w.val 0).countα + (mkIndex w.val 0).countξ)
      (mkIndex w.val 0).countγ)
    (hp : k ≤ pole w.val ∧ (k = pole w.val → (w.val 0).isLeft)) :
    traceProduct (mkIndex w.val 0) x = (mkIndex w.val 0).traceProduct (signed x) := by
  unfold removed at hr
  split at hr
  · rename_i hk
    subst k
    have hh : Leading.High.Valid w := ⟨hr.1, hr.2, noExtra_cyclic he, hp.1⟩
    obtain ⟨ha,hξ⟩ := Nat.add_eq_zero_iff.mp hr.1
    rw [noExtra_product he, hh.traceProduct, ha, hξ, hr.2, pow_zero, pow_zero, one_mul, one_mul]
    rfl
  · have ha : (active w.val).card = k+1 := (mkIndex w.val 0).weight.symm.trans hr
    exact low_equal x w he (low_valid w he ha hp.1 (hp.2 (le_antisymm hp.1 (pole_le_low _ ha))))

def selectedSum (x : Parameters F) (k : ℕ) : Index → F :=
  Set.indicator {i | ¬ extra (index i) ∧
    removed k ((index i).countα + pairs (index i)) (index i).countγ} (residue x k)

theorem selectedSum_eq (x : Parameters F) (k : ℕ) :
    selectedSum x k = Leading.TraceWord.selectedSum (signed x) k := by
  funext i
  by_cases hs : ¬ extra (index i) ∧
      removed k ((index i).countα + pairs (index i)) (index i).countγ
  · have hs' : selected k i := ⟨noExtra_cyclic hs.1, by
      rw [(noExtra_components hs.1).2.2.2.2.2.1]
      exact hs.2⟩
    rw [selectedSum, Leading.TraceWord.selectedSum,
      Set.indicator_of_mem hs, Set.indicator_of_mem hs', residue, contribution]
    by_cases hz : (kernel i).coeff (-((k+1:ℕ):ℤ)) = 0
    · rw [hz, Int.cast_zero, zero_mul, zero_mul]
    have hp := pole_of_coeff i k hz
    obtain ⟨n,w,d⟩ := i
    obtain rfl : d = 0 := selected_slow hs'
    have he := hs.1
    have hr := hs'.2
    rw [index_zero] at he hr ⊢
    rw [product_equal x w he hr hp]
  · rw [selectedSum, Set.indicator_of_notMem hs]
    symm
    by_contra h
    obtain ⟨hg,he⟩ := selected_ne h
    have hn : ¬ extra (index i) := signed_no_extra (x := signed x) hg.1 (by
      intro heq
      apply he
      rw [contribution, heq, mul_zero])
    exact hs ⟨hn, by rw [← (noExtra_components hn).2.2.2.2.2.1]; exact hg.2⟩

end Turns.ReversalFirst
