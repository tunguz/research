import CatalogCollar
import SturmConnected

/- The two adjacent components are intrinsically determined by the signed defect. Every regular point of the Kerr mode curve sees both components. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


open Bifurcation Match Metric

variable {X Y Z : Point} {i : Prop} {b t : ℝ} {B : ℝ × ℝ → ℝ}

variable {n : ℕ}

theorem curve_connected (n : ℕ) : IsConnected (affineMode n) := by
  have e : shooting '' affineMode n={u : Root | ¬Nodal.nonlinear u ∧ Nodal.Resonant u n} := by
    ext v
    obtain ⟨U,rfl⟩ := shooting.surjective v
    rw [shooting.injective.mem_set_image]
    change U.onKerr ∧ _ ↔ ¬¬U.onKerr ∧ _
    simp
  exact shooting.isConnected_image.mp (by rw [e]; exact Bifurcation.connected n)

theorem collar (j : Y ∈ affineMode n) (i : Prop) :
    ∃ X ∈ side i, X.order=n ∧ Y ∈ closure (connectedComponentIn otherSet X) ∧
      ∀ᶠ Z in 𝓝 Y, Z ∈ side i → Z ∈ connectedComponentIn otherSet X := by
  have f : ¬Nodal.nonlinear (shooting Y) := fun o => o j.1
  obtain ⟨B,h⟩ := ((Bifurcation.classification f).2 n).mp j.2
  let a := (coords (shooting Y).val).2.1
  let F := plot Y B
  have m : F (a,0)=Y := plot_eq h.parametrization.2.symm Y
  obtain ⟨d,e,p⟩ := Metric.mem_nhds_iff.mp (plot_near h i)
  let S := ball (a,(0:ℝ)) d ∩ half i
  have g : IsPreconnected (F '' S) :=
    ((convex_ball _ _).inter (half_convex i)).isPreconnected.image F
      (fun _ hy => (p hy.1).1.continuousWithinAt)
  have l : ∀ U ∈ F '' S, U ∈ side i ∧ U.order=n := by
    rintro _ ⟨y,r,rfl⟩
    exact (p r.1).2 r.2
  have z : (a,(0:ℝ)) ∈ closure S := by
    rw [mem_closure_iff_frequently]
    exact (show ∃ᶠ y in 𝓝 (a,(0:ℝ)), y ∈ half i ∧ y ∈ ball (a,0) d from
      (mem_closure_iff_frequently.mp (half_closure i a)).and_eventually (ball_mem_nhds _ e)).mono
        (fun _ h => h.symm)
  obtain ⟨X,r⟩ := (show S.Nonempty from mem_closure_iff_nhds.mp (half_closure i a) _ (ball_mem_nhds _ e)).image F
  have w := g.subset_connectedComponentIn r (F:=otherSet) (fun U hy => (l U hy).1.1)
  refine ⟨X,(l X r).1,(l X r).2,?_,?_⟩
  · have q := (p (mem_ball_self e)).1
    rw [← m]
    exact mem_closure_iff_frequently.mpr (fun o =>
      mem_closure_iff_frequently.mp z (by
        filter_upwards [q.tendsto.eventually o] with y u v
        exact u (w (mem_image_of_mem F v))))
  filter_upwards [plot_inverse h e] with U u
  intro k
  obtain ⟨d,b⟩ := u k.1
  exact w ⟨_,⟨d,in_side.mp k⟩,b⟩

theorem side_closure (j : Y ∈ affineMode n) (i : Prop) : Y ∈ closure (side i) := by
  obtain ⟨U,h,_,w,_⟩ := collar j i
  exact closure_mono (s:=connectedComponentIn otherSet U) (t:=side i)
    (fun Z p => ⟨connectedComponentIn_subset _ _ p,(side_component h.1 p).trans h.2⟩) w

theorem nearby_side (j : Y ∈ affineMode n) (p : X ∈ otherSet)
    (l : Y ∈ closure (connectedComponentIn otherSet X)) :
    ∀ᶠ Z in 𝓝 Y, Z ∈ side X.above → Z ∈ connectedComponentIn otherSet X := by
  obtain ⟨U,_,_,_,w⟩ := collar j X.above
  obtain ⟨Z,r,u⟩ := ((mem_closure_iff_frequently.mp l).and_eventually w).exists
  have d := u ⟨connectedComponentIn_subset _ _ r,side_component p r⟩
  rw [connectedComponentIn_eq r,← connectedComponentIn_eq d]
  exact w

theorem collar_unique (j : Y ∈ affineMode n) (p : X ∈ otherSet)
    (l : Y ∈ closure (connectedComponentIn otherSet X)) (q : Z ∈ side X.above)
    (d : Y ∈ closure (connectedComponentIn otherSet Z)) :
    Z ∈ connectedComponentIn otherSet X := by
  obtain ⟨U,r,u⟩ := ((mem_closure_iff_frequently.mp d).and_eventually (nearby_side j p l)).exists
  have v := u ⟨connectedComponentIn_subset _ _ r,(side_component q.1 r).trans q.2⟩
  rw [connectedComponentIn_eq v,← connectedComponentIn_eq r]
  exact mem_connectedComponentIn q.1


#print axioms curve_connected
#print axioms collar
#print axioms side_closure
#print axioms nearby_side
#print axioms collar_unique
end PC3461.Catalog
end
