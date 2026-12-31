import Turns.ReversalStraightGrowthDetFaceMap

/-! # Mapping the finite determinant through the support subring -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Adjust
open Tensor MvPolynomial

variable {K A : Type*} [CommRing K] [CommRing A]

def var (K : Type*) [CommRing K] (j : Fin 16) : good K := ⟨X j,Good.var j⟩
def lin (K : Type*) [CommRing K] (j : Fin 16) (h : wd (Finsupp.single j 1) = 1) :
    good K := ⟨C (Y K) * X j,Good.yx _ h⟩

def state (K : Type*) [CommRing K] : State (good K) :=
  ⟨var K 5,var K 5 * var K 6,var K 0,var K 1,var K 4,var K 3,
   var K 2 - 2*var K 4,var K 6,lin K 5 (by simp [wd]),2*lin K 0 (by simp [wd]),
   lin K 1 (by simp [wd]),lin K 2 (by simp [wd])⟩

def site (K : Type*) [CommRing K] (m N : ℕ) (j : Fin 3) : Site (good K) :=
  let i := axis K m N j
  let hi := axial (K:=K) m N j
  ⟨i.active,⟨i.w,hi.w⟩,⟨i.W,hi.W⟩,⟨i.z,hi.z⟩,⟨i.u,hi.u⟩⟩

theorem lift_adjusted (m N : ℕ) :
    (⟨adjusted K m N, Good.adjusted m N⟩ : good K) =
      det (state K) (site K m N 0) (site K m N 1) (site K m N 2) := by
  apply Subtype.ext
  change adjusted K m N = (good K).subtype (det (state K) (site K m N 0) (site K m N 1) (site K m N 2))
  rw [map_det]
  rfl

variable {m N : ℕ} (f : good K →+* A)

structure Kills : Prop where
  p : f (var K 0) = 0
  e : f (var K 1) = 0
  c : f (var K 2) = 0
  b : f (var K 3) = 0
  q : f (var K 4) = 0
  ρ : f (var K 5) = 0
  T : f (var K 6) = 0

variable {f}
theorem Kills.special (h : Kills f) : Specialize (state K) f := by
  constructor <;> simp [state,h.p,h.e,h.c,h.b,h.q,h.ρ,h.T]

theorem map_geom {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x : R) (N : ℕ) :
    g (geom x N) = geom (g x) N := by simp [geom]

theorem geom_zero (hN : 0 < N) : geom (0:A) N = 1 := by
  rw [geom,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN),pow_zero]
  intro i _ hi
  rw [zero_pow hi]

theorem Kills.passive (h : Kills f) (hN : 0 < N) (m : ℕ) (j : Fin 3) :
    PassiveOK f (site K m N j) := by
  intro hp
  have hj : ¬ j.val < m := by
    intro ha
    simp [site,axis,ha] at hp
  have hw : (site K m N j).w = var K (wi j)*var K 6 := by
    apply Subtype.ext
    simp [site,axis,hj,var]
  have hz : (site K m N j).z = geom (var K (wi j)*var K 6 - var K 5*var K 6) N := by
    apply Subtype.ext
    change ((site K m N j).z : Ring K) = (good K).subtype (geom (var K (wi j)*var K 6 - var K 5*var K 6) N)
    rw [map_geom]
    simp [site,axis,hj,var,data]
  rw [hw,hz,map_geom]
  simp [h.T,geom_zero hN]


def face (f : good K →+* A) (m : ℕ) (j : Fin 3) : Mask A :=
  if j.val < m then Tensor.active (f (var K (zi j)))
  else Tensor.passive (f (var K (wi j)))

theorem mask_eq (f : good K →+* A) (m N : ℕ) (j : Fin 3) :
    mask f (site K m N j) = face f m j := by
  by_cases h : j.val < m
  · have hz : (site K m N j).z = var K (zi j) := by
      apply Subtype.ext
      simp [site,axis,h,var]
    have ha : (site K m N j).active = true := by simp [site,axis,h]
    rw [mask,hz,ha,face,ite_eq_left h,ite_eq_left rfl]
  · have hw : (site K m N j).W = var K (wi j) := by
      apply Subtype.ext
      simp [site,axis,h,var]
    have ha : (site K m N j).active = false := by simp [site,axis,h]
    simp only [mask,hw,ha,face,ite_eq_right h,Bool.false_eq_true,↓reduceIte]

theorem Kills.map_adjusted (h : Kills f) (hN : 0 < N) (m : ℕ) :
    f ⟨adjusted K m N, Good.adjusted m N⟩ =
    Tensor.top (f (lin K 5 (by simp [wd]))) (2*f (lin K 0 (by simp [wd])))
      (f (lin K 1 (by simp [wd]))) (f (lin K 2 (by simp [wd])))
      (face f m 0) (face f m 1) (face f m 2) := by
  rw [lift_adjusted, top_det h.special (h.passive hN m 0) (h.passive hN m 1)
    (h.passive hN m 2)]
  simp only [mask_eq,state,map_mul,map_ofNat]

end Turns.Reversal.Straight.Infinity.Jet.Adjust
