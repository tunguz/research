import Turns.ReversalRepeatDegreeMoment

/-!
# A filtration for products of independent axis factors

Each axis contributes an ordinary polynomial in the squared step variable,
powers of Y and powers of G. The estimate takes the Laurent constant term
only after forming products on each axis.
-/

noncomputable section
namespace Turns.RepeatDegree

open PowerSeries Axis

variable {R S : Type*} [CommRing R] [CommRing S]

def Upper (n : ℕ) (p : R⟦X⟧) : Prop := ∀ k, n < k → coeff k p = 0

namespace Upper
variable {m n : ℕ} {p q : R⟦X⟧}

theorem mono (hp : Upper m p) (hm : m ≤ n) : Upper n p :=
  fun k hk => hp k (lt_of_le_of_lt hm hk)
theorem zero : Upper m (0 : R⟦X⟧) := fun _ _ => map_zero _
theorem one : Upper m (1 : R⟦X⟧) := by
  intro k hk
  rw [coeff_one, ite_eq_right (by omega : k ≠ 0)]
theorem const (r : R) : Upper m (C r) := by
  intro k hk
  rw [coeff_C, ite_eq_right (by omega : k ≠ 0)]
theorem x : Upper 1 (X : R⟦X⟧) := by
  intro k hk
  rw [coeff_X, ite_eq_right (by omega : k ≠ 1)]
theorem xpow (m : ℕ) : Upper m (X^m : R⟦X⟧) := by
  intro k hk
  rw [coeff_X_pow, ite_eq_right hk.ne']
theorem neg (hp : Upper m p) : Upper m (-p) := by
  intro k hk
  rw [map_neg, hp k hk, neg_zero]
theorem add (hp : Upper m p) (hq : Upper m q) : Upper m (p+q) := by
  intro k hk
  rw [map_add, hp k hk, hq k hk, add_zero]
theorem sub (hp : Upper m p) (hq : Upper m q) : Upper m (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg
theorem mul (hp : Upper m p) (hq : Upper n q) : Upper (m+n) (p*q) := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_antidiagonal] at ha
  by_cases he : m < a.1
  · rw [hp _ he, zero_mul]
  · rw [hq _ (by omega), mul_zero]
theorem map (hp : Upper m p) (f : R →+* S) : Upper m (PowerSeries.map f p) := by
  intro k hk
  rw [coeff_map, hp _ hk, map_zero]

theorem project {f : AxisSeries R} (hf : Upper m f) : Upper m (projectAxis f) := by
  intro k hk
  rw [projectAxis, coeff_mk, ctCoeff, hf _ hk]
  simp

end Upper

theorem ct_Y_bound (m : ℕ) : Upper (2*m) (projectAxis ((Y : AxisSeries R)^m)) := by
  intro k hk
  rw [ct_Y_pow, coeff_expand]
  split
  · rw [num, coeff_mk, Nat.choose_eq_zero_of_lt (by omega : m < k / 2)]
    simp
  · rfl

theorem ct_G_bound (m : ℕ) : Upper (2*m) (projectAxis ((G : AxisSeries R)^m)) := by
  cases m with
  | zero => rw [pow_zero, projectAxis_one]; exact Upper.one
  | succ m =>
    rw [ct_G_pow, Nat.mul_succ]
    exact (ct_Y_bound _).mul (Upper.one.sub (Upper.xpow 2))

theorem ct_mixed_bound (a b : ℕ) :
    Upper (2*(a+b)) (projectAxis ((Y : AxisSeries R)^a * G^b)) := by
  induction a generalizing b with
  | zero => rw [pow_zero, one_mul, zero_add]; exact ct_G_bound _
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero, mul_one, add_zero]; exact ct_Y_bound _
    | succ b =>
      have he : ((1-X^2)^2 : AxisSeries R) =
          PowerSeries.map LaurentPolynomial.C ((1-X^2)^2 : R⟦X⟧) := by
        simp only [map_pow, map_sub, map_one, map_X]
      rw [pow_succ, pow_succ G, mul_mul_mul_comm, Y_mul_G, he, projectAxis_mul,
        show 2*(a+1+(b+1)) = 2*(a+b)+(2+2) by omega, sq (1-X^2)]
      exact (ih b).mul ((Upper.one.sub (Upper.xpow 2)).mul (Upper.one.sub (Upper.xpow 2)))

def Word (m : ℕ) (f : AxisSeries R) : Prop :=
  ∃ (a b k : ℕ) (c : R⟦X⟧), f = Y^a * G^b * PowerSeries.map LaurentPolynomial.C c ∧
    Upper (2*k) c ∧ a+b+k ≤ m

namespace Word
variable {m n : ℕ} {f g : AxisSeries R}

theorem ct (h : Word m f) : Upper (2*m) (projectAxis f) := by
  obtain ⟨a,b,k,c,rfl,hc,hm⟩ := h
  rw [projectAxis_mul]
  exact ((ct_mixed_bound a b).mul hc).mono (by omega)

theorem mul (h : Word m f) (h' : Word n g) : Word (m+n) (f*g) := by
  obtain ⟨a,b,k,c,rfl,hc,hm⟩ := h
  obtain ⟨u,v,j,d,rfl,hd,hn⟩ := h'
  refine ⟨a+u,b+v,k+j,c*d,?_,?_,by omega⟩
  · rw [map_mul, pow_add, pow_add]
    ac_rfl
  · rw [mul_add]
    exact hc.mul hd

theorem one : Word 0 (1 : AxisSeries R) :=
  ⟨0,0,0,1,by simp,Upper.one,le_rfl⟩

theorem Y_one : Word 1 (Y : AxisSeries R) :=
  ⟨1,0,0,1,by simp,Upper.one,le_rfl⟩

theorem G_one : Word 1 (G : AxisSeries R) :=
  ⟨0,1,0,1,by simp,Upper.one,le_rfl⟩

theorem x : Word 1 (X^2 : AxisSeries R) :=
  ⟨0,0,1,X^2,by simp,Upper.xpow 2,le_rfl⟩

theorem const (r : R) : Word 0 (C (LaurentPolynomial.C r)) :=
  ⟨0,0,0,C r,by simp,Upper.const _,le_rfl⟩

end Word

abbrev Three (R : Type*) [CommRing R] :=
  PowerSeries (LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R)))

def ct3 (f : Three R) := projectAxis (projectAxis (projectAxis f))

theorem ct3_add (f g : Three R) : ct3 (f+g) = ct3 f + ct3 g := by
  simp only [ct3, projectAxis_add]

theorem ct3_upper {m : ℕ} {f : Three R} (hf : Upper m f) : Upper m (ct3 f) :=
  hf.project.project.project

inductive Loose : ℕ → Three R → Prop where
  | basic {a b c m : ℕ} {f g h : AxisSeries R} (hf : Word a f) (hg : Word b g) (hh : Word c h)
      (hw : a+b+c ≤ m) : Loose m (independentProduct f g h)
  | add {m : ℕ} {f g : Three R} (hf : Loose m f) (hg : Loose m g) : Loose m (f+g)

namespace Loose

variable {m n : ℕ} {f g : Three R}

theorem ct (hf : Loose m f) : Upper (2*m) (ct3 f) := by
  induction hf with
  | basic hx hy hz hw =>
    rw [ct3, projectAxis_independentProduct]
    exact (hx.ct.mul (hy.ct.mul hz.ct)).mono (by omega)
  | add _ _ ih jh =>
    rw [ct3_add]
    exact ih.add jh

theorem mono (hf : Loose m f) (h : m ≤ n) : Loose n f := by
  induction hf with
  | basic hx hy hz hw => exact basic hx hy hz (hw.trans h)
  | add _ _ ih jh => exact add (ih h) (jh h)

private theorem reorder (a b c d e f : S) :
    a*(b*c) * (d*(e*f)) = (a*d) * (b*e * (c*f)) := by
  rw [mul_mul_mul_comm a, mul_mul_mul_comm b]

private theorem independent_mul (a b c d e f : AxisSeries R) :
    independentProduct a b c * independentProduct d e f =
      independentProduct (a*d) (b*e) (c*f) := by
  simp only [independentProduct, map_mul]
  exact reorder (S := Three R) _ _ _ _ _ _

theorem mul (hf : Loose m f) (hg : Loose n g) : Loose (m+n) (f*g) := by
  induction hf with
  | basic hx hy hz hw =>
    induction hg with
    | basic hu hv hw' hN =>
      rw [independent_mul]
      exact basic (hx.mul hu) (hy.mul hv) (hz.mul hw') (by omega)
    | add _ _ ih jh =>
      rw [mul_add]
      exact add ih jh
  | add _ _ ih jh =>
    rw [add_mul]
    exact add ih jh

end Loose

end Turns.RepeatDegree
