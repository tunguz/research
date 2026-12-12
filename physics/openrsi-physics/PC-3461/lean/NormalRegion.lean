import NormalAtlas

/- Compactness of the stabilizer gives a single ball on which every
stabilizer translate can be expressed in the same normal chart. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action

def round (r : ℝ) := {x : T | dot x x < r^2}

theorem round_open (r : ℝ) : IsOpen (round r) :=
  isOpen_lt (show Continuous (fun x : T => dot x x) by unfold dot; fun_prop) continuous_const

theorem round_zero {r : ℝ} (hr : 0<r) : (0:T) ∈ round r := by
  simpa [round,dot] using sq_pos_of_pos hr

theorem round_scale {r : ℝ} {x : T} (hx : x ∈ round r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • x ∈ round r := by
  change dot (t • x) (t • x) < r^2
  rw [dot_smul',dot_smul,← mul_assoc,← sq]
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (nonneg x) ht') hx

theorem round_small {r : ℝ} (hr : 0<r) : round r ⊆ Metric.ball 0 r := by
  intro x hx
  change dot x x < r^2 at hx
  have k : dot x x=x.1^2+‖x.2‖^2 := by
    rw [dot_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  rw [k] at hx
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff,abs_lt]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> nlinarith [sq_nonneg x.1,sq_nonneg ‖x.2‖]

namespace Atlas
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}

structure Region (a : Atlas H) (p : H) (r : ℝ) : Prop where
  pos : 0<r
  source : round r ⊆ (a.coord p).source
  hits : ∀ t : Torus, t +ᵥ p=p → ∀ x ∈ round r, t +ᵥ a.coord p x ∈ (a.coord p).target

theorem region [ContinuousVAdd Torus H] [T2Space H] (a : Atlas H) (p : H) :
    ∃ r, Region a p r := by
  let S := {t : Torus | t +ᵥ p=p}
  have c : IsClosed S := isClosed_eq (continuous_id.vadd continuous_const) continuous_const
  let W := {z : Torus × T | z.1 +ᵥ a.coord p z.2 ∈ (a.coord p).target}
  have i : S ×ˢ {(0:T)} ⊆ interior W := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x=0 at hx
    subst x
    change t +ᵥ p=p at ht
    have f : ContinuousAt (fun z : Torus × T => z.1 +ᵥ a.coord p z.2) (t,0) :=
      continuousAt_fst.vadd (((a.coord p).continuousAt (a.at_zero p)).comp
        (x:=(t,0)) continuousAt_snd)
    rw [mem_interior_iff_mem_nhds]
    exact f.eventually ((a.coord p).open_target.eventually_mem
      (show t +ᵥ a.coord p 0 ∈ _ by rw [a.point,ht]; exact a.here p))
  obtain ⟨A,U,_,o,m,z,sub⟩ := generalized_tube_lemma c.isCompact isCompact_singleton
    isOpen_interior i
  have b := inter_mem ((a.coord p).open_source.mem_nhds (a.at_zero p))
    (o.mem_nhds (z (mem_singleton _)))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp b
  have j := (round_small hr).trans h
  exact ⟨r,hr,fun _ hx => (j hx).1,
    fun t ht x hx => (show (t,x) ∈ W from interior_subset (sub ⟨m ht,(j hx).2⟩))⟩

#print axioms round_scale
#print axioms round_small
#print axioms region
end Atlas
end PC3461.Field
end
