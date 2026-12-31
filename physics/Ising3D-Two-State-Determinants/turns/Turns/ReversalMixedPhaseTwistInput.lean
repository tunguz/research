import Turns.ReversalMixedPhaseTwist
import Turns.ReversalProjectionJet

/-! # Polynomial specialization of the twisted face of the tensor -/
noncomputable section
namespace Turns.Projection.Jet.FaceTwist
open PowerSeries Turns.Reversal.ProjectionMoments Input

variable {R k : Type*} [CommRing R] [CommRing k] (m : FaceTwist k) (φ : R →+* k)
  (D : Input R)

def point : Fin 3 → k := ![0,m.U.val,m.V.val]

def slope : Fin 3 → k := ![1,0,0]

theorem pV (i : Fin 3) : m.project φ 0 (Turns.Reversal.ProjectionMoments.V i) = m.point i := by
  rw [Turns.Reversal.ProjectionMoments.V,single]
  fin_cases i <;> simp [Face.pick,weight,axis,point]

theorem pW (i : Fin 3) : m.project φ 1 (W i) = (slope (k := k)) i := by
  rw [W,single]
  fin_cases i <;> simp [Face.pick,weight,axis,slope]

theorem pC (x : R) : m.project φ 0 (const x) = φ x := by
  rw [const,single]
  simp [Face.pick,weight]

theorem pC₁ (x : R) : m.project φ 1 (const x) = 0 := by
  rw [const,single]
  simp [Face.pick]

theorem p₁ {a b : Phases R} (ha : Bounded a 0) (hb : Bounded b 1) :
    m.project φ 1 (a*b) = m.project φ 0 a * m.project φ 1 b := m.mul φ ha hb

theorem p₀ {a b : Phases R} (ha : Bounded a 0) (hb : Bounded b 0) :
    m.project φ 0 (a*b) = m.project φ 0 a * m.project φ 0 b := m.mul φ ha hb

theorem pw (ha : φ D.a₀ = 0) (i : Fin 3) :
    m.project φ 0 (D.w i) = 1 - m.point i := by
  rw [w,map_sub,pC,map_add,map_one,ha,add_zero,pV]

theorem pS (ha : φ D.a₀ = 0) (i : Fin 3) :
    m.project φ 1 (D.S i) = (1+m.point i)^2 * (slope (k := k)) i := by
  have hz : Bounded (D.w i - const 2) 0 := by
    rw [sub_eq_add_neg]
    exact (D.w_bound i).add (cc _).neg
  rw [S,sq,m.p₁ φ (hz.mul hz) (wc i),m.p₀ φ hz hz,map_sub,pC,map_ofNat,pw _ _ _ ha,pW]
  ring

theorem pair (i j : Fin 3) :
    m.project φ 1 (D.pair i j) =
      m.point i*(slope (k := k)) j + m.point j*(slope (k := k)) i := by
  have hz : m.project φ 1 1 = 0 := m.pC₁ φ 1
  rw [pair_identity,map_sub,map_add,map_add,hz,m.p₁ φ (vc i) (wc j),
    m.p₁ φ (vc j) (wc i),pV,pV,pW,pW,zero_add,sub_zero]

theorem push_C (a : First R) : m.push φ (C a) = C (m.lower φ a) := by
  ext1 n
  rw [push_coeff,coeff_C,coeff_C]
  split <;> simp

theorem push_X : m.push φ X = X := by
  ext1 n
  rw [push_coeff,coeff_X,coeff_X]
  split <;> simp [lower_one]

theorem push_zeroTerm (a : Phases R) : m.push φ (zeroTerm a) = C (C (m.project φ 0 a)) := by
  rw [zeroTerm,push_C]
  congr 1
  ext1 n
  rw [lower_coeff,coeff_C,coeff_C]
  split
  · subst n; rfl
  · simp

theorem push_firstTerm (a : Phases R) :
    m.push φ (firstTerm a) = C (C (m.project φ 1 a) * X) := by
  rw [firstTerm,push_C]
  congr 1
  ext1 n
  rw [lower_coeff,coeff_C_mul,coeff_C_mul,coeff_X,coeff_X]
  split
  · subst n; simp
  · simp

end Turns.Projection.Jet.FaceTwist
