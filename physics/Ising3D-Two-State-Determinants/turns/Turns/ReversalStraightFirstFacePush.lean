import Turns.ReversalStraightFirstFaceStandard

/-! # Saturated first and second moments at ρ = 0

The extra summand −2tq in ℓ cannot saturate a phase bound. We establish
this directly on the full determinant, before taking a logarithm.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Std
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
open Joint (φ φ_const φ_V φ_W aux scalar_nice aux_nice)
open Turns.Projection
variable {R : Type*} [CommRing R]

structure View (m : Jet.Face) (F : TSeries R) (f : R⟦X⟧⟦X⟧) : Prop where
  good : Good F
  push : m.push constantCoeff F = f

namespace View
variable {m : Jet.Face} {F G : TSeries R} {f g : R⟦X⟧⟦X⟧}

theorem add (hf : View m F f) (hg : View m G g) : View m (F+G) (f+g) :=
  ⟨hf.good.add hg.good,by rw [map_add,hf.push,hg.push]⟩
theorem sub (hf : View m F f) (hg : View m G g) : View m (F-G) (f-g) :=
  ⟨hf.good.sub hg.good,by rw [map_sub,hf.push,hg.push]⟩
theorem mul (hf : View m F f) (hg : View m G g) : View m (F*G) (f*g) :=
  ⟨hf.good.mul hg.good,by rw [m.push_mul _ hf.good hg.good,hf.push,hg.push]⟩
theorem pow (hf : View m F f) (n : ℕ) : View m (F^n) (f^n) :=
  ⟨hf.good.pow n,by rw [m.push_pow _ hf.good,hf.push]⟩
theorem conv (hf : View m F f) (h : f = g) : View m F g := h ▸ hf
theorem one : View m (1 : TSeries R) 1 := ⟨good_one,m.push_one _⟩
theorem two : View m (2 : TSeries R) 2 := by rw [← one_add_one_eq_two,← one_add_one_eq_two]; exact one.add one
theorem Y : View m (X : TSeries R) X := ⟨good_X,m.push_X _⟩
theorem t : View m (C X : TSeries R) 0 := by
  refine ⟨Nice.t.good, ?_⟩
  have h := m.push_firstTerm (constantCoeff : R⟦X⟧ →+* R) (const 1)
  rw [m.pC₁,map_zero,zero_mul,map_zero] at h
  have he : const (1 : R⟦X⟧) = 1 := rfl
  rwa [Input.firstTerm,he,map_one,one_mul] at h

theorem base (x : R) : View m (Joint.scalar R x) (C (C x)) := by
  refine ⟨(scalar_nice x).good, ?_⟩
  change m.push constantCoeff (Input.zeroTerm (const (C x))) = _
  rw [m.push_zeroTerm,m.pC,constantCoeff_C]

theorem a₀ : View m (aux R) 0 := by
  refine ⟨aux_nice.good, ?_⟩
  change m.push constantCoeff (Input.zeroTerm (const (X : R⟦X⟧))) = _
  rw [m.push_zeroTerm,m.pC,constantCoeff_X,map_zero,map_zero]

theorem v (i : Fin 3) : View m (C (C (V i)) : TSeries R) (C (C (m.point R i))) := by
  refine ⟨(Nice.c _ (vc i)).good,?_⟩
  change m.push constantCoeff (Input.zeroTerm (V i : Phases R⟦X⟧)) = _
  rw [m.push_zeroTerm,m.pV]

theorem wt (i : Fin 3) : View m (C (C (W i))*C X : TSeries R)
    (C (C (m.slope R i))*C X) := by
  refine ⟨(Nice.mark _ (wc i)).good,?_⟩
  rw [← map_mul C]
  change m.push constantCoeff (Input.firstTerm (W i : Phases R⟦X⟧)) = _
  rw [m.push_firstTerm,m.pW,map_mul]

end View

variable (m : Jet.Face) (p E B q : R)
local notation "D" => data p E 0 B q
local notation "ψ" => Joint.φ R
local notation "v" => (fun i => C (C (m.point R i)))
local notation "u" => (fun i => C (C (m.slope R i))*C X)
local notation "c" => (C.comp C : R →+* R⟦X⟧⟦X⟧)

theorem view_w (i : Fin 3) : View m (ψ ((D).w i)) (1-v i) := by
  rw [Input.w,map_sub,φ_const]
  simp only [data,φ_V]
  exact ((View.one.add View.a₀).sub (View.v i)).conv (by ring)

theorem view_S (i : Fin 3) : View m (ψ ((D).S i)*C X) ((1+v i)^2*u i) := by
  rw [Input.S,map_mul,map_pow,map_sub,φ_const,φ_W,mul_assoc]
  exact ((((view_w m _ _ _ _ _).sub View.two).pow 2).mul (View.wt i)).conv (by ring)

theorem view_pair (i j : Fin 3) :
    View m (ψ ((D).pair i j)*C X) (v i*u j + v j*u i - 2*0) := by
  rw [Input.pair_identity,map_sub,map_add,map_mul,map_mul,map_add,map_one,
    φ_V,φ_V,φ_W,φ_W,sub_mul,add_mul,mul_assoc,mul_assoc]
  exact ((((View.v i).mul (View.wt j)).add
    ((View.v j).mul (View.wt i))).sub ((View.one.add View.one).mul View.t)).conv (by ring)

theorem view_L (i : Fin 3) :
    View m (Input.Formula.L D ψ X i) (1-1*X*(1-v i)) := by
  rw [Input.Formula.L,map_sub,map_mul,φ_const,φ_const]
  simp only [data,one_pow,mul_one,one_mul]
  exact (View.one.add (View.Y.mul ((View.Y.mul View.a₀).sub (view_w m p E B q i)))).conv (by ring)

theorem view_H (i : Fin 3) :
    View m (Input.Formula.H D ψ X (C X) i)
      (1-1*X*(1-v i) + c p*X*((1+v i)^2*u i-2*0)) := by
  rw [Input.Formula.H,map_sub,map_mul,φ_const,φ_const,sub_mul,mul_assoc]
  exact ((view_L m p E B q i).add (View.Y.mul
    ((((View.base p).add ((View.two.mul (View.Y.mul View.a₀)).mul (View.base E))).mul
      (view_S m p E B q i)).sub ((View.two.mul (View.base p)).mul View.t)))).conv
      (by simp only [RingHom.comp_apply]; ring)

theorem view_F (i : Fin 3) :
    View m (Input.Formula.F D ψ X (C X) i)
      (1-(1-c B)*X*(1-v i) + (c p+c q)*X*((1+v i)^2*u i-2*0)) := by
  rw [Input.Formula.F,map_add,map_mul,φ_const,φ_const,map_sub,map_mul,φ_const,φ_const,
    sub_mul,mul_assoc]
  exact (((view_L m p E B q i).add (View.Y.mul
    (((View.base B).mul (view_w m p E B q i)).add
      ((View.base 0).sub ((View.base (2*q)).mul View.t))))).add
    (View.Y.mul (((((View.base p).add (View.base q)).add ((View.Y.mul View.a₀).mul
    (View.base E))).mul (view_S m p E B q i)).sub (((View.two.mul (View.base p)).add
    (View.two.mul (View.base q))).mul View.t)))).conv
      (by simp only [RingHom.comp_apply,map_zero]; ring)

theorem view_cross (i j : Fin 3) :
    View m (Input.Formula.pairTerm D ψ X (C X) i j) (c E * X^2 * (v i*u j + v j*u i-2*0)) := by
  rw [Input.Formula.pairTerm,map_mul,φ_const,mul_assoc]
  exact ((View.Y.pow 2).mul (((View.base E).mul ((View.one.sub View.a₀).pow 2)).mul
    (view_pair m p E B q i j))).conv (by simp only [RingHom.comp_apply]; ring)

theorem view_det :
    View m (determinant p E 0 B q) (Jet.scaled 1 (c B) (c p) (c E) (c q) X 0 v u) := by
  have h := view_H m p E B q
  have f := view_F m p E B q
  have d (i j k : Fin 3) := ((((h i).sub (f i)).mul (f j)).mul (f k)).sub
      ((view_cross m p E B q i j).mul (f k))
  exact (((((f 0).mul (f 1)).mul (f 2)).add (d 0 1 2)).add (d 1 2 0)).add (d 2 0 1)

end Turns.Reversal.Straight.First.Face.Std

