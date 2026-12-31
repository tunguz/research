import Turns.ReversalStraightGrowthDetFaceLift
import Turns.ReversalStraightGrowthLogAxes
import Turns.ReversalStraightGrowthPhase
import Turns.ReversalStraightGrowthHead

/-! # The exposed determinant of one projected window, with active variables retained -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries LaurentNorm Boundary ProjectionMoments

namespace Adjust
variable {K A : Type*} [CommRing K] [CommRing A]
    (φ : K →+* A) (p E c r : A) (m : ℕ)

def present := (phaseHom φ p E c r m).comp (leadingHom K)

theorem present_var (j : Fin 16) :
    present φ p E c r m (var K j) =
      if wd (Finsupp.single j 1) = 0 then phaseVars p E c r m j else 0 := by
  change phaseHom φ p E c r m (leading K (MvPolynomial.X j)) = _
  rw [leading_x]
  split
  · exact phaseHom_X _ _ _ _ _ _ _
  · exact map_zero _

theorem present_lin (j : Fin 16) (hj : wd (Finsupp.single j 1) = 1) :
    present φ p E c r m (lin K j hj) = phaseVars p E c r m j := by
  change phaseHom φ p E c r m
    (leading K (MvPolynomial.C (Y K) * MvPolynomial.X j)) = _
  rw [leading_yx j hj,phaseHom_X]

theorem present_kills : Kills (present φ p E c r m) := by
  constructor <;> rw [present_var] <;> simp [wd,phaseVars]

def visible (r : A) (m : ℕ) (j : Fin 3) : Tensor.Mask (Series (Phases A)) :=
  if j.val < m then Tensor.active (phaseC A (ProjectionMoments.W j))
  else Tensor.passive (wave (liftC A r) ⟨j.val - m,by omega⟩)

theorem present_face (j : Fin 3) :
    face (present φ p E c r m) m j = visible r m j := by
  have hz : phaseVars p E c r m (zi j) = minusVar A m j := by fin_cases j <;> rfl
  have hw : phaseVars p E c r m (wi j) = waveVar r m j := by fin_cases j <;> rfl
  have hz' : wd (Finsupp.single (zi j) 1) = 0 := by fin_cases j <;> simp [wd,zi]
  have hw' : wd (Finsupp.single (wi j) 1) = 0 := by fin_cases j <;> simp [wd,wi]
  rw [face,present_var,present_var,hz',hw',hz,hw,visible,minusVar,waveVar]
  split_ifs <;> first | rfl | contradiction

theorem present_det {N : ℕ} (hN : 0 < N) :
    phaseHom φ p E c r m (leading K (adjusted K m N)) =
    masked (liftC A r) (liftC A (2*p)) (liftC A E) (liftC A c)
      (visible r m 0) (visible r m 1) (visible r m 2) := by
  have h := (present_kills φ p E c r m).map_adjusted hN m
  rw [present_lin,present_lin,present_lin,present_lin,present_face,present_face,present_face] at h
  have he : shift (liftC A (2*p)) = 2 * shift (liftC A p) := by
    rw [two_mul,map_add,shift_add,two_mul]
  rw [masked,he,← map_pow]
  exact h

theorem phases_c (x : A) : Active.phases (Active.k x) = liftC A x := by
  change Active.phases (MvPolynomial.monomial 0 x) = _
  rw [Active.phases_monomial,map_zero]
  rfl

theorem phases_x (j : Fin 3) :
    Active.phases (MvPolynomial.X j : Active.P A) = ProjectionMoments.W j := by
  change Active.phases (MvPolynomial.monomial (Finsupp.single j 1) 1) = _
  rw [Active.phases_monomial]
  fin_cases j <;> simp [Active.invExponent,ProjectionMoments.W,ProjectionMoments.axis]

theorem change_wave {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (j : Fin 3) : change f (wave a j) = wave (f a) j := by
  simp only [wave,change,map_add,map_mul,map_C,map_X,AddMonoidAlgebra.mapRingHom_single]

theorem phases_t (j : Fin 3) :
    change Active.phases (Active.t j : Series (Active.P A)) =
      phaseC A (ProjectionMoments.W j) := by
  simp only [Active.t,change,constantPhase,phaseC,RingHom.comp_apply,map_C]
  change C ((AddMonoidAlgebra.mapRingHom Walk.Site Active.phases)
    (AddMonoidAlgebra.single 0 (MvPolynomial.X j))) = _
  rw [AddMonoidAlgebra.mapRingHom_single,phases_x]
  rfl



section Change
variable {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (a b d e : R)

theorem change_T0 : change g (T0 a b d e) = T0 (g a) (g b) (g d) (g e) := by
  simp only [T0,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.passive,Bool.false_eq_true,↓reduceIte,map_add,map_sub,map_mul,map_pow,map_ofNat,
    map_one,map_zero,change_wave,change_shift]

theorem change_T1 (t : Series R) :
    change g (T1 a b d e t) = T1 (g a) (g b) (g d) (g e) (change g t) := by
  simp only [T1,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.passive,Tensor.active,Bool.false_eq_true,↓reduceIte,map_add,map_sub,map_mul,map_pow,
    map_ofNat,map_one,map_zero,change_wave,change_shift]

theorem change_T2 (t u : Series R) :
    change g (T2 a b d e t u) = T2 (g a) (g b) (g d) (g e) (change g t) (change g u) := by
  simp only [T2,masked,Tensor.top,Tensor.topH,Tensor.topU,Tensor.topCross,Tensor.tri,
    Tensor.passive,Tensor.active,Bool.false_eq_true,↓reduceIte,map_add,map_sub,map_mul,map_pow,
    map_ofNat,map_one,map_zero,change_wave,change_shift]

theorem change_T3 (t u v : Series R) :
    change g (T3 a b d e t u v) =
      T3 (g a) (g b) (g d) (g e) (change g t) (change g u) (change g v) := by
  rw [T3_eq,T3_eq,map_one]

theorem rotate (i j k : Tensor.Mask (Series R)) :
    masked a b d e i j k = masked a b d e j k i := by
  rw [masked,Tensor.top,Tensor.top,Tensor.tri,Tensor.tri]
  ring

end Change

theorem phases_axes (r D E c : A) {m : ℕ} (hm : m ≤ 3) :
    change Active.phases (polyAxes r D E c m) =
      masked (liftC A r) (liftC A D) (liftC A E) (liftC A c)
        (visible r m 0) (visible r m 1) (visible r m 2) := by
  rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl|rfl|rfl|rfl
  · rw [polyAxes,change_T0,change_T0]
    change T0 (Active.phases (Active.k r)) (Active.phases (Active.k D))
      (Active.phases (Active.k E)) (Active.phases (Active.k c)) = _
    rw [phases_c,phases_c,phases_c,phases_c]
    rfl
  · rw [polyAxes,Active.one,change_T1,phases_c,phases_c,phases_c,phases_c,phases_t,
      rotate _ _ _ _ (visible r 1 0)]
    rfl
  · rw [polyAxes,Active.two,change_T2,phases_c,phases_c,phases_c,phases_c,phases_t,
      phases_t,rotate _ _ _ _ (visible r 2 0),rotate _ _ _ _ (visible r 2 1)]
    rfl
  · rw [polyAxes,Active.three,change_T3,phases_c,phases_c,phases_c,phases_c,phases_t,
      phases_t,phases_t]
    · rfl
    all_goals decide

end Adjust

theorem phase_adjusted {K A : Type*} [CommRing K] [CommRing A]
    (φ : K →+* A) (p E c r : A) {m N : ℕ} (hm : m ≤ 3) (hN : 0 < N) :
    phaseHom φ p E c r m (leading K (adjusted K m N)) =
      change Active.phases (polyAxes r (2*p) E c m) := by
  rw [Adjust.present_det φ p E c r m hN,Adjust.phases_axes _ _ _ _ hm]

end Turns.Reversal.Straight.Infinity.Jet
