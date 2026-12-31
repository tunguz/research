import Turns.ReversalProjectionFace
import Turns.ReversalProjectionJet

/-! # Polynomial specialization of each saturated face of the tensor -/
noncomputable section
namespace Turns.Projection.Jet.Face
open PowerSeries Turns.Reversal.ProjectionMoments Input

variable {R k : Type*} [CommRing R] [CommRing k] (m : Face) (φ : R →+* k)
  (D : Input R)

def point (k : Type*) [CommRing k] : Fin 3 → k :=
  match m with
  | one => ![0,1,1]
  | _ => ![0,0,1]

def slope (k : Type*) [CommRing k] : Fin 3 → k :=
  match m with
  | one | left => ![1,0,0]
  | both => ![1,1,0]
  | right => ![0,1,0]

theorem pV (i : Fin 3) : m.project φ 0 (V i) = m.point k i := by
  rw [V,single]
  cases m <;> fin_cases i <;> simp [pick,axis,point]

theorem pW (i : Fin 3) : m.project φ 1 (W i) = m.slope k i := by
  rw [W,single]
  cases m <;> fin_cases i <;> simp [pick,axis,slope]

theorem pC (x : R) : m.project φ 0 (const x) = φ x := by
  rw [const,single]
  cases m <;> simp [pick]

theorem pC₁ (x : R) : m.project φ 1 (const x) = 0 := by
  rw [const,single]
  cases m <;> simp [pick]

theorem p₁ {a b : Phases R} (ha : Bounded a 0) (hb : Bounded b 1) :
    m.project φ 1 (a*b) = m.project φ 0 a * m.project φ 1 b := m.mul φ ha hb

theorem p₀ {a b : Phases R} (ha : Bounded a 0) (hb : Bounded b 0) :
    m.project φ 0 (a*b) = m.project φ 0 a * m.project φ 0 b := m.mul φ ha hb

theorem pw (ha : φ D.a₀ = 0) (i : Fin 3) :
    m.project φ 0 (D.w i) = 1 - m.point k i := by
  rw [w,map_sub,pC,map_add,map_one,ha,add_zero,pV]

theorem pS (ha : φ D.a₀ = 0) (i : Fin 3) :
    m.project φ 1 (D.S i) = (1+m.point k i)^2 * m.slope k i := by
  have hz : Bounded (D.w i - const 2) 0 := by
    rw [sub_eq_add_neg]
    exact (D.w_bound i).add (cc _).neg
  rw [S,sq,m.p₁ φ (hz.mul hz) (wc i),m.p₀ φ hz hz,map_sub,pC,map_ofNat,pw _ _ _ ha,pW]
  ring

theorem pair (i j : Fin 3) :
    m.project φ 1 (D.pair i j) =
      m.point k i*m.slope k j + m.point k j*m.slope k i := by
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

end Turns.Projection.Jet.Face
