import Turns.ReversalRepeatDegreeBounds

/-!
# Weak and strict degree bounds on the three axes

In the strict case, a term at full weight must be an ordinary polynomial
in the step variable of degree at most the weight. Cross terms with an
inverse factor are still admitted when the total weight has slack.
-/
noncomputable section
namespace Turns.RepeatDegree
open Axis PowerSeries

variable {R : Type*} [CommRing R]

def ax (i : Fin 3) : AxisSeries R →+* Three R :=
  let e := (LaurentPolynomial.C (R := LaurentPolynomial R)).comp LaurentPolynomial.C
  ![PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ e),
    (PowerSeries.map LaurentPolynomial.C).comp
      (PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.C)),
    (PowerSeries.map LaurentPolynomial.C).comp (PowerSeries.map LaurentPolynomial.C)] i

theorem ax_x (i : Fin 3) : ax i X = (X : Three R) := by
  fin_cases i <;> simp [ax]

theorem ax_word (i : Fin 3) {m : ℕ} {f : AxisSeries R} (h : Word m f) :
    Loose m (ax i f) := by
  fin_cases i
  · have he : (ax (0 : Fin 3) f) = independentProduct f 1 1 := by
      simp only [ax, independentProduct, Matrix.cons_val_zero, map_one, mul_one]
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 by rfl, he]
    exact .basic h .one .one (by omega)
  · have he : (ax (1 : Fin 3) f) = independentProduct 1 f 1 := by
      simp [ax, independentProduct]
    rw [show (⟨1, by decide⟩ : Fin 3) = 1 by rfl, he]
    exact .basic .one h .one (by omega)
  · have he : (ax (2 : Fin 3) f) = independentProduct 1 1 f := by
      simp [ax, independentProduct]
    rw [show (⟨2, by decide⟩ : Fin 3) = 2 by rfl, he]
    exact .basic .one .one h (by omega)

theorem ax_upper (i : Fin 3) {m : ℕ} {f : AxisSeries R} (h : Upper m f) :
    Upper m (ax i f) := by
  intro k hk
  fin_cases i <;> simp [ax, coeff_map, h k hk]

def scalar (R : Type*) [CommRing R] : R →+* Three R :=
  C.comp (LaurentPolynomial.C.comp (LaurentPolynomial.C.comp LaurentPolynomial.C))

private theorem scalar_neg_one (f : Three R) : scalar R (-1) * f = -f := by
  have h : scalar R (-1) + 1 = 0 := by
    rw [← map_one (scalar R), ← map_add, neg_add_cancel, map_zero]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = scalar R (-1) * f + 1 * f := by rw [one_mul]
    _ = 0 := by rw [← add_mul, h, zero_mul]

namespace Loose

variable {n : ℕ} {f g : Three R}

theorem const (r : R) : Loose 0 (scalar R r) := by
  have he : scalar R r = independentProduct 1 1 (C (LaurentPolynomial.C r)) := by
    simp only [scalar, RingHom.comp_apply, independentProduct, map_one, one_mul, map_C]
  rw [he]
  exact .basic .one .one (.const _) le_rfl

theorem one : Loose n (1 : Three R) := by
  have he := const (1:R)
  rw [map_one] at he
  exact he.mono (Nat.zero_le _)

theorem neg (hf : Loose n f) : Loose n (-f) := by
  have he := (const (-1:R)).mul hf
  rw [scalar_neg_one, zero_add] at he
  exact he

theorem sub (hf : Loose n f) (hg : Loose n g) : Loose n (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem x : Loose 1 (X^2 : Three R) := by
  rw [← ax_x 0, ← map_pow]
  exact ax_word _ .x

theorem z (i : Fin 3) : Loose 1 (ax i Z : Three R) := by
  have h : (Z : AxisSeries R) = 1+X^2-Y := by rw [Y_eq]; ring
  rw [h, map_sub, map_add, map_one, map_pow, ax_x]
  exact (one.add x).sub (ax_word _ .Y_one)

theorem r (i : Fin 3) : Loose 1 (ax i (Y - (1-X^2) - (1-X^2) + G) : Three R) := by
  simp only [map_add, map_sub, map_one, map_pow, ax_x]
  exact (((ax_word _ .Y_one).sub (one.sub x)).sub (one.sub x)).add (ax_word _ .G_one)

end Loose

inductive Valid (strict : Bool) : ℕ → Three R → Prop where
  | full {m : ℕ} {f : Three R} (h : Loose m f) (hu : Upper m f) : Valid strict m f
  | low {m n : ℕ} {f : Three R} (h : Loose m f) (hm : m ≤ n) (hl : strict = true → m < n) :
      Valid strict n f
  | add {m : ℕ} {f g : Three R} (hf : Valid strict m f) (hg : Valid strict m g) :
      Valid strict m (f+g)

namespace Valid

variable {m n : ℕ} {f g : Three R} {s : Bool}

theorem loose (hf : Valid s m f) : Loose m f := by
  induction hf with
  | full h _ => exact h
  | low h hm _ => exact h.mono hm
  | add _ _ ih jh => exact .add ih jh

theorem ct (hf : Valid s m f) : Upper (2*m) (ct3 f) := hf.loose.ct

theorem ct_strict (hf : Valid true m f) (hm : 0 < m) : coeff (2*m) (ct3 f) = 0 := by
  induction hf with
  | full _ h => exact ct3_upper h _ (by omega)
  | low h _ hl => exact h.ct _ (by have := hl rfl; omega)
  | add _ _ ih jh => rw [ct3_add, map_add, ih hm, jh hm, add_zero]

theorem mul (hf : Valid s m f) (hg : Valid s n g) : Valid s (m+n) (f*g) := by
  induction hf with
  | full hx hu =>
    induction hg with
    | full hy hv => exact .full (hx.mul hy) (hu.mul hv)
    | low hy hk hl => exact .low (hx.mul hy) (by omega) (fun he => by have := hl he; omega)
    | add _ _ ih jh => rw [mul_add]; exact .add ih jh
  | low hx hk hl => exact .low (hx.mul hg.loose) (by omega) (fun he => by have := hl he; omega)
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh

theorem const (r : R) : Valid s 0 (scalar R r) := .full (.const r) (.const _)

theorem one : Valid s m (1 : Three R) := .full .one .one

theorem zero : Valid s m (0 : Three R) := by
  have h := (Loose.const (0:R)).mono (Nat.zero_le m)
  rw [map_zero] at h
  exact .full h .zero

theorem neg (hf : Valid s m f) : Valid s m (-f) := by
  have he := (const (s := s) (-1:R)).mul hf
  rw [scalar_neg_one, zero_add] at he
  exact he

theorem sub (hf : Valid s m f) (hg : Valid s m g) : Valid s m (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} (t : Finset ι) (p : ι → Three R) (h : ∀ i ∈ t, Valid s m (p i)) :
    Valid s m (∑ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem z (i : Fin 3) : Valid s 1 (ax i Z : Three R) := by
  refine .full (Loose.z i) (ax_upper _ ?_)
  rw [Z, ray_X, ray_X]
  exact ((Upper.const _).mul Upper.x).add ((Upper.const _).mul Upper.x)

theorem base (h : Loose m f) : Valid false m f := .low h le_rfl (by simp)

end Valid

end Turns.RepeatDegree
