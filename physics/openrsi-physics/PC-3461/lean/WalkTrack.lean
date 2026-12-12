import WalkAxis
import WalkGlue

/- A single global section with proper distance varying from zero to L. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}

structure Track (a : Data H) (d : Line.Model H) where
  f : Segment → ℝ × H
  zero : (f left).1=0
  arc : ∀ x, Local a d f x

theorem build [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H]
    (a : Data H) (d : Line.Model H) : Nonempty (Track a d) := by
  obtain ⟨f,z,h⟩ := assemble (pieces a d)
  exact ⟨⟨f,z,h⟩⟩

namespace Track
local instance : Nonempty Segment := ⟨left⟩
variable (k : Track a d)

def ρ (x : Segment) := (k.f x).1
def L := k.ρ right
def pos (t : ℝ) := Function.invFunOn k.ρ univ t
def path (t : ℝ) := (k.f (k.pos t)).2

theorem cont : Continuous k.f := continuous_iff_continuousAt.mpr fun x => (k.arc x).cont
theorem continuous : Continuous k.ρ := k.cont.fst
@[simp] theorem start : k.ρ left=0 := k.zero

theorem inc : StrictMono k.ρ := by
  intro x y h
  obtain ⟨z,hz,hmax⟩ := isClosed_Icc.isCompact.exists_isMaxOn (nonempty_Icc.mpr h.le)
    k.continuous.continuousOn
  have e : z=y := by
    by_contra ne
    obtain ⟨w,hw,hh⟩ := after (hz.2.lt_of_ne ne) (k.arc z).order
    exact (not_le_of_gt (hh.1 hw.1)) (hmax (show w ∈ Icc x y from
      ⟨hz.1.trans hw.1.le,hw.2.le⟩))
  subst z
  obtain ⟨w,hw,hh⟩ := after h (k.arc x).order
  exact lt_of_lt_of_le (hh.1 hw.1) (hmax (Ioo_subset_Icc_self hw))

theorem positive : 0<k.L := by
  rw [← k.start]
  exact k.inc (show left < right from show (-1:ℝ)<1 by norm_num)

theorem ran (x : Segment) : k.ρ x ∈ Icc 0 k.L :=
  ⟨k.start ▸ k.inc.monotone (show left≤x from x.property.1),
    k.inc.monotone (show x≤right from x.property.2)⟩

theorem image : k.ρ '' univ = Icc 0 k.L := by
  refine Subset.antisymm (image_subset_iff.mpr (fun x _ => k.ran x)) ?_
  rw [← k.start]
  have : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact isPreconnected_univ.intermediate_value (mem_univ left) (mem_univ right)
    k.continuous.continuousOn

@[simp] theorem back (x : Segment) : k.pos (k.ρ x)=x :=
  (k.inc.injective.injOn (s:=univ)).leftInvOn_invFunOn (mem_univ x)

theorem forward {t : ℝ} (ht : t ∈ Icc 0 k.L) : k.ρ (k.pos t) = t := by
  rw [← k.image] at ht
  obtain ⟨x,_,rfl⟩ := ht
  rw [k.back]

theorem inverse : ContinuousOn k.pos (Icc 0 k.L) := by
  have h := (k.continuous.isClosedEmbedding k.inc.injective).isInducing
  rw [h.continuousOn_iff]
  exact continuousOn_id.congr (fun t ht => k.forward ht)

theorem path_cont : ContinuousOn k.path (Icc 0 k.L) := k.cont.snd.comp_continuousOn k.inverse

theorem project (t : ℝ) : d.σ (k.path t) = k.pos t := (k.arc _).here

@[simp] theorem pos_zero : k.pos 0 = left := by rw [← k.start,k.back]
@[simp] theorem pos_L : k.pos k.L = right := k.back _

theorem middle {t : ℝ} (ht : t ∈ Ioo 0 k.L) : (k.pos t).val ∈ Global.J := by
  have h := k.forward (Ioo_subset_Icc_self ht)
  exact ⟨show left < k.pos t from k.inc.lt_iff_lt.mp (by rw [k.start,h]; exact ht.1),
    show k.pos t < right from k.inc.lt_iff_lt.mp (by rw [h]; exact ht.2)⟩
end Track

#print axioms build
#print axioms Track.cont
#print axioms Track.inc
#print axioms Track.positive
#print axioms Track.image
#print axioms Track.forward
#print axioms Track.inverse
#print axioms Track.path_cont
#print axioms Track.project
#print axioms Track.middle
end PC3461.Walk
end
