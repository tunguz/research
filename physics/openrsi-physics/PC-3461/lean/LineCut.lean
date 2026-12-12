import LineLift
import LineArc

/- Wind one chart once around the circle and collapse its complement. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

/-- A real coordinate allowed to be constant outside an interval.
Its intermediate levels are singletons. -/
structure Cut (X : Type*) [TopologicalSpace X] where
  f : X → ℝ
  cont : Continuous f
  bounds : ∀ x, f x ∈ Icc 0 1
  unique : ∀ {x y}, f x ∈ Ioo 0 1 → f x = f y → x = y

structure Patch (f : ℝ → X) (a b : ℝ) : Prop where
  lt : a < b
  cont : ContinuousOn f (Icc a b)
  inj : InjOn f (Icc a b)
  opened : IsOpen (f '' Ioo a b)

variable {f : ℝ → X} {a b : ℝ}
def unit (a b r : ℝ) := (r-a)/(b-a)

theorem unit_range (h : a < b) {r : ℝ} (hr : r ∈ Icc a b) :
    unit a b r ∈ Icc 0 1 := by
  have p := sub_pos.mpr h
  exact ⟨div_nonneg (sub_nonneg.mpr hr.1) p.le,
    (div_le_one p).mpr (sub_le_sub hr.2 le_rfl)⟩

theorem unit_strict (h : a < b) : StrictMono (unit a b) :=
  fun _ _ he => div_lt_div_of_pos_right (sub_lt_sub_right he a) (sub_pos.mpr h)

theorem inverse_cont [T2Space X] {S : Set ℝ} (hs : IsCompact S)
    (c : ContinuousOn f S) (g : X → ℝ)
    (r : ∀ a ∈ S, g (f a) = a) : ContinuousOn g (f '' S) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let p : S → (f '' S) := fun x => ⟨f x,mem_image_of_mem _ x.property⟩
  have cp : Continuous p := (continuousOn_iff_continuous_domRestrict.mp c).subtype_mk _
  have sp : Function.Surjective p := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have q := Topology.IsQuotientMap.of_surjective_continuous sp cp
  rw [continuousOn_iff_continuous_domRestrict,q.continuous_iff]
  exact continuous_subtype_val.congr fun z => (r _ z.property).symm

namespace Patch
variable [T2Space X] (p : Patch f a b)
include p

theorem circle :
    ∃ F : X → UnitAddCircle, Continuous F ∧
      (∀ t ∈ Icc a b, F (f t) = ↑(unit a b t)) ∧
      ∀ x ∉ f '' Ioo a b, F x = 0 := by
  classical
  let g := Function.invFunOn f (Icc a b)
  let F (y : X) : UnitAddCircle := if y ∈ f '' Icc a b then ↑(unit a b (g y)) else 0
  have inv (t) (ht : t ∈ Icc a b) : g (f t) = t := p.inj.leftInvOn_invFunOn ht
  have val (t) (ht : t ∈ Icc a b) : F (f t) = ↑(unit a b t) := by
    simp only [F,mem_image_of_mem f ht,ite_true,inv t ht]
  have z (x) (hx : x ∉ f '' Ioo a b) : F x = 0 := by
    by_cases hh : x ∈ f '' Icc a b
    · obtain ⟨t,ht,rfl⟩ := hh
      rw [val t ht]
      rcases ht.1.eq_or_lt with h|h
      · subst t
        simp [unit]
      rcases ht.2.eq_or_lt with k|k
      · subst t
        rw [unit,div_self (sub_ne_zero.mpr p.lt.ne'),AddCircle.coe_period]
      exact (hx (mem_image_of_mem f ⟨h,k⟩)).elim
    exact ite_eq_right hh
  have cv := inverse_cont isCompact_Icc p.cont g inv
  have cr : Continuous (fun t => (↑(unit a b t) : UnitAddCircle)) :=
    (AddCircle.isCoveringMap_coe 1).continuous.comp
      ((continuous_id'.sub continuous_const).div_const _)
  have ca : ContinuousOn F (f '' Icc a b) := (cr.comp_continuousOn cv).congr
    (fun _ hx => ite_eq_left hx)
  have cb : ContinuousOn F (f '' Ioo a b)ᶜ := continuousOn_const.congr fun x hx => z x hx
  have h := ca.union_of_isClosed cb (isCompact_Icc.image_of_continuousOn p.cont).isClosed
    p.opened.isClosed_compl
  refine ⟨F,continuousOn_univ.mp (h.mono ?_),val,z⟩
  intro x _
  by_cases e : x ∈ f '' Ioo a b
  · exact Or.inl (image_mono Ioo_subset_Icc_self e)
  exact Or.inr e
end Patch

#print axioms unit_strict
#print axioms inverse_cont
#print axioms Patch.circle
end PC3461.Line
end
