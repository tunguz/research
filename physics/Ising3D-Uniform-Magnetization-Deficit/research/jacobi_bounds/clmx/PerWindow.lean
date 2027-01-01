import PerBase
import IsingI.Harnack.Cut
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
Small ordinary cubes in any periodic lattice, including cubes straddling
one or more seams. The one extra lattice layer in the side condition
ensures equality of the oriented nearest-neighbor couplings.
-/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI Harnack BoxHit
open UniqueCFT.Overlap

variable {n r : ℕ}

theorem J_nonneg (x y : T n) : 0 ≤ J n x y :=
  Finset.sum_nonneg fun _ _ => ite_nonneg criticalBeta_nonneg le_rfl

theorem embed_injOn (x : T n) (h : 2*r<n) :
    Set.InjOn (embed n x) (↑(box r) : Set Site) := by
  intro a ha b hb eq
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc] at ha hb
  funext i
  have hc : (a i : ZMod n) = (b i : ZMod n) := add_left_cancel
    (show x i + (a i : ZMod n) = x i + (b i : ZMod n) from congrFun eq i)
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  apply (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ?_)).symm
  rw [abs_lt]
  obtain ⟨_,_⟩ := ha i
  obtain ⟨_,_⟩ := hb i
  omega

theorem embed_step (x : T n) (z : Site) (i : Fin 3) :
    embed n x (z + Pi.single i 1) = embed n x z + Pi.single i 1 := by
  funext j
  simp only [embed, Pi.add_apply, Pi.single_apply, Int.cast_add]
  split <;> simp [add_assoc]

def localMap (x : T n) (h : 2*(r+1)<n) : ↥(box r) ↪ T n where
  toFun z := embed n x z.val
  inj' := fun a b e => Subtype.ext (embed_injOn (r := r) x (by omega) a.property b.property e)

def origin (r : ℕ) : ↥(box r) := ⟨0, by simp [box, Fintype.mem_piFinset]⟩

@[simp] theorem localMap_origin (x : T n) (h : 2*(r+1)<n) :
    localMap x h (origin r) = x := by
  change embed n x 0 = x
  funext i
  simp [embed]

private theorem step_mem (z : Site) (i : Fin 3) (h : latticeRadius z < r) :
    z + Pi.single i 1 ∈ box r ∧ z - Pi.single i 1 ∈ box r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor <;> intro j <;> have hc := coord_bound z j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split <;> omega

theorem window (x : T n) (h : 2*(r+1)<n) :
    WindowEmbedding (J n) (localMap x h) (origin r) r := by
  refine ⟨J_nonneg, ?_, ?_⟩
  · intro i j
    rw [grid_coupling_eq_wall]
    unfold J Wall.J
    refine Finset.sum_congr rfl fun a _ => ?_
    have hi := mem_box_iff_latticeRadius_le.mp i.property
    have hj := mem_box_iff_latticeRadius_le.mp j.property
    have e : localMap x h j = localMap x h i + Pi.single a 1 ↔
        j.val = i.val + Pi.single a 1 := by
      change embed n x j.val = embed n x i.val + Pi.single a 1 ↔ _
      rw [← embed_step]
      exact ⟨embed_injOn x h (mem_box_iff_latticeRadius_le.mpr (by omega))
        (step_mem (r := r+1) i.val a (by omega)).1, congrArg _⟩
    simp only [e]
  · intro i hi v hv
    change latticeRadius (i.val - 0) < r at hi
    rw [sub_zero] at hi
    have inb (a : Fin 3) : localMap x h i ≠ v + Pi.single a 1 := by
      intro e
      apply hv
      refine ⟨⟨_, (step_mem i.val a hi).2⟩, ?_⟩
      apply add_right_cancel (b := Pi.single a 1)
      change embed n x (i.val - Pi.single a 1) + Pi.single a 1 = _
      rw [← embed_step, sub_add_cancel]
      exact e
    have outb (a : Fin 3) : v ≠ localMap x h i + Pi.single a 1 := by
      intro e
      apply hv
      refine ⟨⟨_, (step_mem i.val a hi).1⟩, ?_⟩
      exact (embed_step x i.val a).trans e.symm
    simp [J, inb, outb]

end Ising3D.Per
