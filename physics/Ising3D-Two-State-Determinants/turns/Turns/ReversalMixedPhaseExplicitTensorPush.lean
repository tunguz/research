import Turns.ReversalMixedPhaseExplicitTensorDefs

/-! # The saturated active face with explicit markers -/

noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments Input Turns.RepeatDegree
open Turns.Projection.Jet Face

variable {R k : Type*} [CommRing R] [CommRing k] (m : Face) (φ : R →+* k)
  (D : Input R)

theorem project_w (i : Fin 3) :
    m.project φ 0 (D.w i) = 1 + φ D.a₀ - m.point k i := by
  rw [w,map_sub,pC,map_add,map_one,pV]

theorem project_S (i : Fin 3) :
    m.project φ 1 (D.S i) = (1-φ D.a₀ + m.point k i)^2 * m.slope k i := by
  have hz : Bounded (D.w i - const 2) 0 := by
    rw [sub_eq_add_neg]
    exact (D.w_bound i).add (cc _).neg
  rw [S,sq,m.p₁ φ (hz.mul hz) (wc i),m.p₀ φ hz hz,map_sub,pC,map_ofNat,
    project_w,pW]
  ring

def low (M r a y v : R) := 1 + y*(r*M^2-M*(1+a-v))

def upper (M P E r a y v u : R) :=
  low M r a y v + y*(P+2*r*E)*(1-a+v)^2*u

def full (M B P E Q r a l y v u : R) :=
  low M r a y v + y*(B*(1+a-v)+l) + y*(P+Q+r*E)*(1-a+v)^2*u

def scaledMarked (M B P E Q r a l y : R) (v u : Fin 3 → R) : R :=
  let h := fun j => upper M P E r a y (v j) (u j)
  let f := fun j => full M B P E Q r a l y (v j) (u j)
  let d := fun j k n => (h j-f j)*f k*f n - E*(1-a)^2*y^2*(v j*u k+v k*u j)*f n
  f 0 * f 1 * f 2 + d 0 1 2 + d 1 2 0 + d 2 0 1

theorem pushL (i : Fin 3) :
    m.push φ (D.L i) =
      low (C (C (φ D.M))) (C (C (φ D.ρ))) (C (C (φ D.a₀))) X (C (C (m.point k i))) := by
  have hg := zeroTerm_bound (show Bounded (const (D.ρ * D.M^2) - const D.M * D.w i) 0 by
    rw [sub_eq_add_neg]
    exact (cc _).add ((cc _).mul (D.w_bound i)).neg)
  rw [L,map_add,push_one,m.push_mul φ good_X hg,push_X,push_zeroTerm,map_sub,
      pC,m.p₀ φ (cc _) (D.w_bound i),pC,project_w]
  simp only [low,map_mul,map_sub,map_add,map_pow,map_one]

theorem pushH (i : Fin 3) :
    m.push φ (D.H i) =
      upper (C (C (φ D.M))) (C (C (φ D.p))) (C (C (φ D.E)))
        (C (C (φ D.ρ))) (C (C (φ D.a₀))) X (C (C (m.point k i))) (C (C (m.slope k i))*C X) := by
  have hg := firstTerm_bound
    (show Bounded (const (D.p + 2 * D.ρ * D.E) * D.S i - const (2 * D.p)) 1 by
      rw [sub_eq_add_neg]
      exact ((cc _).mul (D.S_bound i)).add ((cc _).mono (Nat.zero_le _)).neg)
  rw [H,map_add,pushL,m.push_mul φ good_X hg,push_X,push_firstTerm,map_sub,
    m.p₁ φ (cc _) (D.S_bound i),pC,pC₁,project_S]
  simp only [upper,map_mul,map_add,map_one,map_pow,map_sub,map_zero,map_ofNat]
  ring

theorem pushF (i : Fin 3) :
    m.push φ (D.F i) =
      full (C (C (φ D.M))) (C (C (φ D.B))) (C (C (φ D.p))) (C (C (φ D.E)))
        (C (C (φ D.q))) (C (C (φ D.ρ))) (C (C (φ D.a₀))) (C (C (φ D.ℓ)))
        X (C (C (m.point k i))) (C (C (m.slope k i))*C X) := by
  have hd := zeroTerm_bound (((cc D.B).mul (D.w_bound i)).add (cc D.ℓ))
  have hg := firstTerm_bound
    (show Bounded (const (D.p + D.q + D.ρ * D.E) * D.S i - const (2 * D.p + 2 * D.q)) 1 by
      rw [sub_eq_add_neg]
      exact ((cc _).mul (D.S_bound i)).add ((cc _).mono (Nat.zero_le _)).neg)
  rw [F,map_add,map_add,pushL,m.push_mul φ good_X hd,m.push_mul φ good_X hg,
    push_X,push_zeroTerm,push_firstTerm,map_sub,m.p₁ φ (cc _) (D.S_bound i),
    pC,pC₁,project_S,map_add (m.project φ 0),m.p₀ φ (cc _) (D.w_bound i),
    pC,pC,project_w]
  simp only [full,map_mul,map_add,map_one,map_pow,map_sub,map_zero]
  ring

theorem pushDelta (i j l : Fin 3) :
    m.push φ (D.delta i j l) =
      (m.push φ (D.H i) - m.push φ (D.F i)) * m.push φ (D.F j) * m.push φ (D.F l) -
      C (C (φ D.E))*(1-C (C (φ D.a₀)))^2*X^2 *
        (C (C (m.point k i))*(C (C (m.slope k j))*C X) +
        C (C (m.point k j))*(C (C (m.slope k i))*C X))*m.push φ (D.F l) := by
  have hq := (D.H_good i).sub (D.F_good i)
  have hg := firstTerm_bound ((cc (D.E * (1-D.a₀)^2)).mul (D.pair_bound i j))
  rw [delta,map_sub,m.push_mul φ (hq.mul (D.F_good j)) (D.F_good l),
    m.push_mul φ hq (D.F_good j),map_sub,m.push_mul φ ((good_X.pow 2).mul hg) (D.F_good l),
    m.push_mul φ (good_X.pow 2) hg,m.push_pow φ good_X,push_X,push_firstTerm,
    m.p₁ φ (cc _) (D.pair_bound i j),pC,m.pair φ D]
  simp only [map_mul,map_add,map_one,map_pow,map_sub]
  ring

theorem pushQuotient :
    m.push φ D.quotient = scaledMarked (C (C (φ D.M))) (C (C (φ D.B)))
      (C (C (φ D.p))) (C (C (φ D.E))) (C (C (φ D.q)))
      (C (C (φ D.ρ))) (C (C (φ D.a₀))) (C (C (φ D.ℓ))) X
      (fun i => C (C (m.point k i))) (fun i => C (C (m.slope k i))*C X) := by
  rw [quotient,map_add,map_add,map_add,m.push_mul φ ((D.F_good 0).mul (D.F_good 1)) (D.F_good 2),
    m.push_mul φ (D.F_good 0) (D.F_good 1)]
  simp only [pushDelta,pushF,pushH,scaledMarked]

end Turns.ReversalMixed.Phase.Explicit
