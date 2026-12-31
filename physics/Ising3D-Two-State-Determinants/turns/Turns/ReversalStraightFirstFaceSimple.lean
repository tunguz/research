import Turns.ReversalProjectionMomentsLog

/-!
# Simple poles in the straight first variation at every order in ρ

Put a = ρ/Y before expanding in the thermal variable Y. The coefficient
ring holds power series in a. This removes the Laurent shifts until the
end of the calculation, when the order-r coefficient is multiplied by
Y⁻ʳ. We never evaluate a Laurent phase variable at zero.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole
variable {R : Type*} [CommRing R] {P Q : PS R} {n r : ℕ}

/-- Polynomial in Y, nonnegative in each phase exponent. -/
structure Safe (P : PS R) : Prop where
  bound : Bound 0 P
  poly : Pole.Poly P

theorem Safe.one : Safe (1 : PS R) :=
  ⟨by simpa using bound_scalar (1 : R⟦X⟧),Pole.Poly.one⟩

theorem Safe.Y : Safe (X : PS R) :=
  ⟨by simpa using bound_scalar (X : R⟦X⟧),Pole.Poly.X⟩

theorem Safe.v (i : Fin 3) : Safe (C (V i) : PS R) :=
  ⟨(Near.phase (m := 1) i).bound, Pole.Poly.const _⟩

theorem Safe.c (x : R⟦X⟧) : Safe (C (const x)) := by
  constructor
  · intro i
    rw [coeff_C]; split
    · exact cc _
    · exact bounded_zero
  · exact Pole.Poly.const _

theorem Safe.mul (h : Safe P) (h' : Safe Q) : Safe (P*Q) :=
  ⟨h.bound.mul h'.bound, h.poly.mul h'.poly⟩
theorem Safe.add (h : Safe P) (h' : Safe Q) : Safe (P+Q) :=
  ⟨h.bound.add h'.bound, h.poly.add h'.poly⟩
theorem Safe.sub (h : Safe P) (h' : Safe Q) : Safe (P-Q) :=
  ⟨h.bound.sub h'.bound, h.poly.sub h'.poly⟩

theorem Safe.pow (h : Safe P) (k : ℕ) : Safe (P^k) := by
  induction k with
  | zero => simpa using Safe.one (R := R)
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- Once V₀ removes the possible simple inverse phase, the whole
one-axis test vanishes, regardless of the other two phase exponents. -/
theorem active_clear (h : Bound 1 P) :
    output 1 r (P * C (V 0)) = 0 := by
  ext1 j
  rw [output,coeff_mk,coeff_mul_C,map_zero]
  have he : V 0 = step 0 (0 : R⟦X⟧) := by simp [step,const]
  change coeff r (T (xi R) (omegaSeries R) (omegaSeries R) _) = 0
  rw [he,T_step]
  simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
  suffices project (coeff j P) (shift 0 (xi R)) (omegaSeries R) (omegaSeries R) = 0 by
    rw [show T (shift 0 (xi R)) (omegaSeries R) (omegaSeries R) (coeff j P) = 0 from this]
    exact map_zero _
  unfold project Finsupp.sum
  apply Finset.sum_eq_zero
  intro e he'
  have hc := h j e he'
  unfold cost at hc
  have hh : 0 ≤ e.1 + 1 := by omega
  simp [shift,xi_eq,not_lt_of_ge hh]

theorem output_sub (m r : ℕ) (P Q : PS R) :
    output m r (P-Q) = output m r P - output m r Q := by ext1; simp [output]

theorem T_const (P : Phases R) (f g h : ℤ → R) (a : R) :
    T f g h (P*const a) = T f g h P * a := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [add_mul,map_add,hb,hc,map_add,add_mul]
  | single e t =>
    rw [const,AddMonoidAlgebra.single_mul_single,add_zero,T_single,T_single]
    ring

def a (R : Type*) [CommRing R] : PS R := C (const X)

theorem output_a_zero :
    output 1 0 (P * a R) = 0 := by
  ext1 j
  rw [output,coeff_mk,a,coeff_mul_C,map_zero]
  change coeff 0 (T _ _ _ _) = _
  rw [T_const,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,mul_zero]

theorem output_a_succ :
    output 1 (r+1) (P * a R) = output 1 r P := by
  ext1 j
  rw [output,coeff_mk,a,coeff_mul_C,output,coeff_mk]
  change coeff (r+1) (T _ _ _ _) = coeff r (T _ _ _ _)
  rw [T_const,coeff_succ_mul_X]


/-- If a polynomial denominator specializes to one at the inactive point,
its projected coefficients are polynomial in Y. We only ask that the
denominator can be cleared after multiplying by any safe numerator. -/
theorem inactive_clear (hP : Bound 1 P) (hQ : Safe Q) (hl : Local 1 (1-Q))
    (hp : ∀ W : PS R, Safe W → Pole.Poly (output 1 r (P*Q*W))) :
    Pole.Poly (output 1 r P) := by
  have hd := Safe.one.sub hQ
  have step (t k : ℕ) (h : 3 * max (2*r) 1 < t+k) :
      Pole.Poly (output 1 r (P * (1-Q)^k)) := by
    induction t generalizing k with
    | zero =>
      rw [zero_add] at h
      rw [output_nil k h hP hl]
      exact Pole.Poly.zero
    | succ t ih =>
      rw [show P * (1-Q)^k = P*Q*(1-Q)^k + P*(1-Q)^(k+1) by ring, output_add]
      exact (hp _ (hd.pow _)).add (ih _ (by omega))
  simpa using step (3 * max (2*r) 1+1) 0 (by omega)

/-- Remove a perturbation by a, and by the active phase. The former
strictly lowers the moment order, while the latter is annihilated exactly. -/
theorem elementary {U W : PS R} (hP : Bound 1 P) (hQ : Safe Q) (hl : Local 1 (1-Q))
    (hu : Safe U) (hw : Safe W)
    (hp : Pole.Poly (P*((1-X)*(Q + U*a R) + W*C (V 0)))) (r : ℕ) :
    ∀ B : PS R, Safe B → Pole.Poly (output 1 r (P*(1-X)*B)) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro B hb
    have hb₀ := (hP.mul (Safe.one.sub Safe.Y).bound).mul hb.bound
    apply inactive_clear hb₀ hQ hl
    intro D hd
    have h₁ : Pole.Poly (output 1 r (P*(1-X)*(B*D*U)*a R)) := by
      cases r with
      | zero => rw [output_a_zero]; exact Pole.Poly.zero
      | succ j =>
        rw [output_a_succ]
        exact ih _ (Nat.lt_succ_self j) _ ((hb.mul hd).mul hu)
    have h₂ := active_clear (r := r) (hP.mul ((hb.mul hd).mul hw).bound)
    rw [show P*(1-X)*B*Q*D =
      P*((1-X)*(Q + U*a R) + W*C (V 0))*(B*D) -
      P*(1-X)*(B*D*U)*a R - P*(B*D*W)*C (V 0) by ring,
      output_sub,output_sub,h₂,sub_zero]
    exact ((hp.mul (hb.poly.mul hd.poly)).output 1 r).sub h₁

def L (R : Type*) [CommRing R] (i : Fin 3) : PS R :=
  (1-X)*(1-X*a R) + X*C (V i)

def L₀ (R : Type*) [CommRing R] (i : Fin 3) : PS R :=
  1-X + X*C (V i)

theorem safe_L (i : Fin 3) : Safe (L R i) :=
  ((Safe.one.sub Safe.Y).mul (Safe.one.sub (Safe.Y.mul (Safe.c _)))).add
    (Safe.Y.mul (Safe.v _))

theorem safe_L₀ (i : Fin 3) : Safe (L₀ R i) :=
  (Safe.one.sub Safe.Y).add (Safe.Y.mul (Safe.v _))

theorem near_L₀ (i : Fin 3) (hi : i ≠ 0) : Near 1 (L₀ R i) 1 := by
  have hy : Near 1 (X : PS R) X := by simpa using Near.lift (m := 1) (X : R⟦X⟧)
  have h1 : Near 1 (1 : PS R) 1 := by simpa using Near.lift (m := 1) (1 : R⟦X⟧)
  have hp : point R⟦X⟧ 1 i = 1 := by fin_cases i <;> simp_all [point]
  simpa [hp,L₀] using (h1.sub hy).add (hy.mul (Near.phase i))

/-- One factor (1−Y) suffices at every ρ order. The denominators may
coalesce or cancel, and the input Y series may have unbounded support. -/
theorem simple (hP : Bound 1 P)
    (hp : Pole.Poly (P*(L R 0 * L R 1 * L R 2))) (r : ℕ) :
    Pole.Poly (output 1 r P * (1-X)) := by
  let Q := L₀ R 1 * L₀ R 2
  let U := 1 - (1 + X*L R 1*L R 2 + (1-X)*X*(L₀ R 1 + L R 2))
  let W := X*L R 1*L R 2
  have hQ : Safe Q := (safe_L₀ _).mul (safe_L₀ _)
  have hU : Safe U := Safe.one.sub ((Safe.one.add ((Safe.Y.mul (safe_L _)).mul
    (safe_L _))).add (((Safe.one.sub Safe.Y).mul Safe.Y).mul ((safe_L₀ _).add (safe_L _))))
  have hW : Safe W := (Safe.Y.mul (safe_L _)).mul (safe_L _)
  have hq : Local 1 (1-Q) := by
    have h := ((near_L₀ (R := R) 1 (by decide)).mul (near_L₀ 2 (by decide))).localVar
    simpa [Q] using h
  have eq : L R 0 * L R 1 * L R 2 = (1-X)*(Q+U*a R) + W*C (V 0) := by
    unfold Q U W L L₀
    ring
  rw [eq] at hp
  have h := elementary hP hQ hq hU hW hp r 1 Safe.one
  rw [mul_one] at h
  rw [← output_scalar,map_sub,map_one,PowerSeries.map_X]
  exact h

end Turns.Reversal.Straight.First.Face

