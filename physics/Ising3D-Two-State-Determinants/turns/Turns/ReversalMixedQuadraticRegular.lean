import Turns.ReversalDecayDenominator

/-!
# The complementary denominator in the active quadratic sector

At order two in the amplitude there are at most two negative phase
powers altogether. A factor of either active variable thus kills a
summand of the projection, uniformly in the inactive moment and the
thermal degree. We keep this precision throughout denominator clearing.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Quad
open PowerSeries Finset RepeatDegree
open scoped Polynomial

variable {R : Type*} [CommRing R] {P Q D : PS R} {k : ℕ}

def Clean (u : PS R) : Prop :=
  ∃ a b : PS R, Bound 2 a ∧ Bound 2 b ∧ Poly (u - a * C (V 0) - b * C (V 1))

theorem annihilate (i : Fin 3) (hi : i.val < 2) (F : Phases R⟦X⟧) (hf : Bounded F 2) :
    T (xi R) (xi R) (omegaSeries R) (F * V i) = 0 := by
  have hs : V i = step (R := R⟦X⟧) i 0 := by
    change _ = V i - AddMonoidAlgebra.singleZeroRingHom _
    rw [map_zero,sub_zero]
  rw [hs,T_step]
  change project _ _ _ _ = 0
  unfold project Finsupp.sum
  refine sum_eq_zero fun e he => ?_
  have hc := hf e he
  unfold cost at hc
  fin_cases i
  · by_cases h : 0 ≤ e.1+1
    · simp [shift,xi_eq,not_lt_of_ge h]
    · simp [xi_eq,not_lt_of_ge (by omega : 0 ≤ e.2.1)]
  · by_cases h : 0 ≤ e.2.1+1
    · simp [shift,xi_eq,not_lt_of_ge h]
    · simp [xi_eq,not_lt_of_ge (by omega : 0 ≤ e.1)]
  · contradiction

theorem output_vanish (i : Fin 3) (hi : i.val < 2) (hp : Bound 2 P) (r : ℕ) :
    output 2 r (P * C (V i)) = 0 := by
  ext1 j
  rw [output,coeff_mk,coeff_mul_C,map_zero]
  change coeff r (T (xi R) (xi R) (omegaSeries R) _) = 0
  rw [annihilate i hi _ (hp _),map_zero]

theorem bound_zero : Bound k (0 : PS R) := by
  intro j
  rw [map_zero]; exact bounded_zero

theorem bound_one : Bound 0 (1 : PS R) := by simpa using bound_scalar (1 : R⟦X⟧)

theorem bound_pow (h : Bound 0 P) (d : ℕ) : Bound 0 (P^d) := by
  induction d with
  | zero => rw [pow_zero]; exact bound_one
  | succ d ih => rw [pow_succ]; exact ih.mul h

namespace Clean

theorem of_poly (h : Poly P) : Clean P :=
  ⟨0,0,bound_zero,bound_zero,by simpa using h⟩

theorem sub (hp : Clean P) (hq : Clean Q) : Clean (P-Q) := by
  obtain ⟨a,b,ha,hb,h⟩ := hp
  obtain ⟨u,v,hu,hv,k⟩ := hq
  refine ⟨a-u,b-v,ha.sub hu,hb.sub hv,?_⟩
  convert h.sub k using 1
  ring

theorem add (hp : Clean P) (hq : Clean Q) : Clean (P+Q) := by
  simpa using hp.sub ((of_poly Poly.zero).sub hq)

theorem mul (hp : Clean P) (hq : Bound 0 Q) (hu : Poly Q) : Clean (P*Q) := by
  obtain ⟨a,b,ha,hb,h⟩ := hp
  refine ⟨a*Q,b*Q,ha.mul hq,hb.mul hq,?_⟩
  convert h.mul hu using 1
  ring

theorem sum {ι : Type*} {s : Finset ι} {f : ι → PS R} (h : ∀ i ∈ s, Clean (f i)) :
    Clean (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact of_poly Poly.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem poly (hp : Clean P) (r : ℕ) : Poly (output 2 r P) := by
  obtain ⟨a,b,ha,hb,h⟩ := hp
  have ht := h.output 2 r
  have hs (A B : PS R) : output 2 r (A-B) = output 2 r A - output 2 r B := by
    ext1 n; simp [output]
  rwa [hs,hs,output_vanish 0 (by decide) ha, output_vanish 1 (by decide) hb,
    sub_zero,sub_zero] at ht

end Clean


/-- The power required depends on moment order and the algebraic
denominator, and is independent of the thermal degree. -/
private theorem cleared {r : ℕ} (s k d : ℕ)
    (hk : 3 * max (2*r) 2 + d < k+s)
    (hP : Bound 2 P) (hQ : Bound 0 Q) (hq : Poly Q) (hd : Poly D)
    (hD : Bound 0 D) (hl : Local 2 (D-Q)) (h : Clean (P*Q^d)) :
    Poly (output 2 r (P * (D-Q)^k * D^s)) := by
  induction s generalizing P d k with
  | zero =>
    rw [pow_zero, mul_one, output_nil k (by omega : 3 * max (2*r) 2 < k) hP hl]
    exact Poly.zero
  | succ s ih =>
    cases d with
    | zero =>
      rw [pow_zero,mul_one] at h
      exact ((h.mul (bound_pow (hD.sub hQ) _) ((hd.sub hq).pow k)).mul
        (bound_pow hD _) (hd.pow _)).poly _
    | succ d =>
      have h₁ := ih k d (by omega) (hP.mul hQ)
        (by rwa [mul_assoc, ← pow_succ'])
      have h₂ := ih (k+1) (d+1) (by omega) hP h
      rw [show P * (D-Q)^k * D^(s+1) =
          P*Q*(D-Q)^k*D^s + P*(D-Q)^(k+1)*D^s by ring, output_add]
      exact h₁.add h₂

theorem clean_localized (D : R[X]) (d r : ℕ)
    (hP : Bound 2 P) (hq : Poly Q)
    (hn : Near 2 Q (D : R⟦X⟧)) (h : Clean (P*Q^d)) :
    Decay.Localized D (output 2 r P) := by
  have hp := cleared (3 * max (2*r) 2 + d + 1) 0 d
    (by omega : 3 * max (2*r) 2 + d < 0+(3 * max (2*r) 2 + d + 1)) hP hn.bound hq
    ((Poly.coe D).map _) (bound_scalar _) hn.localVar h
  rw [pow_zero, mul_one, ← map_pow, output_scalar, ← Polynomial.coe_pow] at hp
  exact ⟨_,hp.polynomial⟩

theorem poly_sum {ι : Type*} {s : Finset ι} {f : ι → PS R} (h : ∀ i ∈ s, Poly (f i)) :
    Poly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Poly.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem bound_sum {ι : Type*} {s : Finset ι} {f : ι → PS R} (h : ∀ i ∈ s, Bound k (f i)) :
    Bound k (∑ i ∈ s, f i) := by
  intro j
  rw [map_sum]
  exact bounded_sum fun i hi => h i hi j

variable {f g : (PS R)⟦X⟧}

theorem coeff_bound_mul (hf : ∀ n, Bound k (coeff n f))
    (hg : ∀ n, Bound 0 (coeff n g)) (n : ℕ) : Bound k (coeff n (f*g)) := by
  rw [coeff_mul]
  exact bound_sum fun i _ => (hf _).mul (hg _)

theorem coeff_poly_mul (hf : ∀ n, Poly (coeff n f))
    (hg : ∀ n, Poly (coeff n g)) (n : ℕ) : Poly (coeff n (f*g)) := by
  rw [coeff_mul]
  exact poly_sum fun i _ => (hf _).mul (hg _)

/-- Eliminate positive total degrees by multiplying the nth row by
the (n+1)st power of the initial denominator. -/
theorem clean_coeff (hg : ∀ n, Bound 0 (coeff n g)) (hp : ∀ n, Poly (coeff n g))
    (he : ∀ n, Clean (coeff n (f*g))) (n : ℕ) :
    Clean (coeff n f * coeff 0 g ^ (n+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh := (he n).mul (bound_pow (hg 0) n) ((hp 0).pow n)
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
      Nat.sub_self,add_mul,mul_assoc (coeff n f),← pow_succ',sum_mul] at hh
    have low : Clean (∑ j ∈ range n, coeff j f * coeff (n-j) g * coeff 0 g ^ n) := by
      refine Clean.sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have h := ((ih j hj').mul (bound_pow (hg 0) (n-(j+1)))
        ((hp 0).pow _)).mul (hg (n-j)) (hp _)
      rwa [mul_assoc (coeff j f),← pow_add,Nat.add_sub_of_le (by omega),mul_right_comm] at h
    simpa using hh.sub low

theorem localized {d : R[X]} (hf : ∀ n, Bound 2 (coeff n f))
    (hg : ∀ n, Bound 0 (coeff n g)) (hp : ∀ n, Poly (coeff n g))
    (hn : Near 2 (coeff 0 g) (d : R⟦X⟧))
    (he : ∀ n, Clean (coeff n (f*g^2))) (n r : ℕ) :
    Decay.Localized d (output 2 r (coeff n f)) := by
  rw [pow_two] at he
  have hh := clean_coeff (coeff_bound_mul hg hg) (coeff_poly_mul hp hp) he n
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
    ← pow_two,← pow_mul] at hh
  exact clean_localized d _ r (hf n) (hp 0) hn hh

end Turns.Reversal.ProjectionMoments.Pole.Quad
