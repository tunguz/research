import OverlapSlope
import Mathlib.Analysis.Calculus.MeanValue

/- UNIFORM_SHOT.md. The independent variables are orbit time and the
angle in half turns. The Prüfer lift itself and the endpoint germs are
external. The length proof uses local derivatives, not integral bounds. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Shot

theorem speed {g r u v : ℝ} (h : v = 0) (hu : u ≠ 0) :
    (u*(10*u-3*r*v/2) - v*(r*u-g*v))/(u^2+v^2) = 10 := by
  rw [h]
  field_simp
  ring

variable {a b c : ℝ} {θ : ℝ → ℝ}

/-- All intermediate integer levels are reached once and no others occur. -/
theorem levels {n : ℕ} (hab : a < b) (hc : Continuous θ)
    (ha : 0 < θ a ∧ θ a < 1) (hb : (n:ℝ) < θ b ∧ θ b < (n:ℝ)+1)
    (hp : ∀ k : ℤ, ∀ x ∈ Icc a b, θ x = k → ∃ d : ℝ, 0 < d ∧ HasDerivAt θ d x)
    (k : ℤ) :
    ((∃ x ∈ Icc a b, θ x = k) ↔ 1 ≤ k ∧ k ≤ (n:ℤ)) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, θ x = k → θ y = k → x = y := by
  have up {i : ℤ} {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) (hst : s < t)
      (hi : (i:ℝ) ≤ θ s) : (i:ℝ) < θ t :=
    Overlap.noReturn hc hst hi (fun x hx => hp i x (Icc_subset_Icc hs ht hx))
  constructor
  · constructor
    · rintro ⟨x,hx,hk⟩
      have h0 : (0:ℝ) < k := by
        rw [← hk]
        rcases hx.1.eq_or_lt with rfl | h
        · exact ha.1
        · simpa using up (i := 0) le_rfl hx.2 h (by simpa using ha.1.le)
      have hn : (k:ℝ) < (n:ℝ)+1 := by
        rcases hx.2.eq_or_lt with h | h
        · rw [← hk,h]
          exact hb.2
        exact (up hx.1 le_rfl h hk.ge).trans hb.2
      have h0' : (0:ℤ) < k := by exact_mod_cast h0
      have hn' : k < (n:ℤ)+1 := by exact_mod_cast hn
      omega
    · rintro ⟨hu,hv⟩
      have hu' : (1:ℝ) ≤ k := by exact_mod_cast hu
      have hv' : (k:ℝ) ≤ n := by exact_mod_cast hv
      exact intermediate_value_Icc hab.le hc.continuousOn
        ⟨ha.2.le.trans hu', hv'.trans hb.1.le⟩
  intro x hx y hy hxk hyk
  rcases lt_trichotomy x y with h|h|h
  · exact ((up hx.1 hy.2 h hxk.ge).ne hyk.symm).elim
  · exact h
  exact ((up hy.1 hx.2 h hyk.ge).ne hxk.symm).elim

def V (g r : ℝ) := 35*g/2 - 5/2 - 35*r^2/16

theorem comparison {g r l j p co si : ℝ} (hg : g ≤ 1)
    (hl : 0 ≤ l) (hj : 0 ≤ j) (hu : co^2+si^2 = 1) :
    5/12 - 35/48*r*p ≤ 15*co^2 + V g r*si^2 -
      35/8*(6*g-2-r^2/2) + 35/24*(6*g+l+j-4-r*p/2) := by
  have h : V g r ≤ 15 := by unfold V; linarith [sq_nonneg r]
  have h' := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg co)
  have mv := congrArg (fun z => V g r*z) hu
  unfold V at *
  linarith

structure Orbit (F r p U : ℝ → ℝ) (a b : ℝ) : Prop where
  data : ∀ x ∈ Icc a b, ∃ g l j co si : ℝ,
    g ≤ 1 ∧ 0 ≤ l ∧ 0 ≤ j ∧ co^2 + si^2 = 1 ∧ |r x| ≤ 3 ∧ |p x| ≤ 14 ∧
    HasDerivAt F (15*co^2+V g (r x)*si^2) x ∧
    HasDerivAt r (6*g-2-(r x)^2/2) x ∧
    HasDerivAt p (6*g+l+j-4-r x*p x/2) x ∧ HasDerivAt U (p x) x

variable {F r p U : ℝ → ℝ}

def energy (F r p : ℝ → ℝ) (x : ℝ) := F x - 35/8*r x + 35/24*p x

theorem Orbit.half (H : Orbit F r p U a b) (hab : a ≤ b)
    {k : ℝ} (hk : a < b → ∀ x ∈ Icc a b, r x*p x ≤ k*p x) :
    5/12*(b-a) ≤ energy F r p b - energy F r p a + 35/48*k*(U b-U a) := by
  rcases hab.eq_or_lt with e|lt
  · subst b; simp
  have hk := hk lt
  let f := fun x => energy F r p x + 35/48*k*U x - 5/12*x
  have pos (x : ℝ) (hx : x ∈ Icc a b) : ∃ d, 0 ≤ d ∧ HasDerivAt f d x := by
    obtain ⟨g,l,j,co,si,hg,hl,hj,hu,_,_,df,dr,dp,dU⟩ := H.data x hx
    have hd := ((((df.sub (dr.const_mul (35/8))).add (dp.const_mul (35/24))).add
      (dU.const_mul (35/48*k))).sub ((hasDerivAt_id' x).const_mul (5/12)))
    exact ⟨_, by linarith only [comparison (r := r x) (p := p x) hg hl hj hu,hk x hx], hd⟩
  have inc : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (pos x hx).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun x hx => (pos x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨d,h,h'⟩ := pos x (interior_subset hx)
    rwa [h'.deriv]
  have h := inc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold f at h
  linarith

theorem Orbit.length (H : Orbit F r p U a b) {n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hc : c ∈ Icc a b) (hL : a < c → ∀ x ∈ Icc a c, 0 ≤ p x)
    (hR : c < b → ∀ x ∈ Icc c b, p x ≤ 0)
    (h₁ : U c - U a ≤ B) (h₂ : U c - U b ≤ B)
    (hF : F b - F a ≤ 13*((n:ℝ)+1)) :
    b-a+4 < 32*((n:ℝ)+1) + 166 + 11*B := by
  have L : Orbit F r p U a c := ⟨fun x hx => H.data x (Icc_subset_Icc le_rfl hc.2 hx)⟩
  have R : Orbit F r p U c b := ⟨fun x hx => H.data x (Icc_subset_Icc hc.1 le_rfl hx)⟩
  have l := L.half hc.1 (k := 3) (fun lt x hx => by
    obtain ⟨_,_,_,_,_,_,_,_,_,hr,_⟩ := L.data x hx
    exact mul_le_mul_of_nonneg_right (abs_le.mp hr).2 (hL lt x hx))
  have h := R.half hc.2 (k := -3) (fun lt x hx => by
    obtain ⟨_,_,_,_,_,_,_,_,_,hr,_⟩ := R.data x hx
    exact mul_le_mul_of_nonpos_right (abs_le.mp hr).1 (hR lt x hx))
  obtain ⟨_,_,_,_,_,_,_,_,_,ra,pa,_⟩ := L.data a (left_mem_Icc.mpr hc.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,rb,pb,_⟩ := R.data b (right_mem_Icc.mpr hc.2)
  unfold energy at l h
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith only [l,h,hF,h₁,h₂,(abs_le.mp ra).2,(abs_le.mp rb).1,
    (abs_le.mp pa).1,(abs_le.mp pb).2,hn,hB]

/-- Regular mode ratio in the variable t = Q/(Q')². -/
theorem ratio {t g h d e c h' d' e' : ℝ} (hd : d ≠ 0) (he : e = d*h)
    (he' : e' = d'*h + d*h')
    (da : (1-2*c*t)*d' = 2*c*d+g*e)
    (ea : t*(1-2*c*t)*e' = -3*e-10*d+3*c*t*e) :
    (1-2*c*t)*(t*h'+3*h) = -10-5*c*t*h-t*g*h^2 := by
  apply mul_left_cancel₀ hd
  rw [he] at da
  rw [he, he'] at ea
  linarith only [ea, congrArg (fun z => t*h*z) da]

/-- The terminal phase test uses a genuine nonzero vector even on the affine locus. -/
theorem collinear {u v u₀ v₀ h : ℝ} (hu : u₀ ≠ 0) (hv : v₀ = h*u₀) :
    u*v₀-v*u₀ = 0 ↔ v = h*u := by
  rw [hv]
  constructor
  · intro he
    apply mul_right_cancel₀ hu
    linarith only [he]
  · intro he
    rw [he]
    ring

#print axioms ratio
#print axioms collinear
#print axioms speed
#print axioms levels
#print axioms comparison
#print axioms Orbit.half
#print axioms Orbit.length

end PC3461.Projection.Shot
