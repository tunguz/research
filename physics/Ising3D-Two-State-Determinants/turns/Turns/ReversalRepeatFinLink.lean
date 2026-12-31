import Turns.ReversalRepeatFinLinkSeries

/-!
# From the secondary ideal targets to the residue classification

The 18th walk is recovered from the integral divided row identity
and not from its divided value. For subsequent equations we take
the cube root only after projecting to the degree prescribed by
the second scale. This uses the exact Frobenius identity in the
formal grading variable, with no assumption on the lifts.
-/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
open MvPolynomial

variable {k : Type*} [Field k] [CharP k 3]
variable {U : ZPoly} {R : ℕ → Poly} {q : ℤ}

theorem root_six (p : Fin 6 → k) :
    PowerSeries.coeff 1 (Root R p 6) = p 5 := by
  simp [Root,row,sixth,values,scaled,grade,Repeated.weight,mul_pow,
    ← map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]

theorem coeff_six (hd : Decoded U R) (p : Fin 6 → k) :
    PowerSeries.coeff 3 (Z p 6) = p 5 ^ 3 := by
  rw [← root_spec hd p (n:=6) ⟨by decide,by decide,by decide⟩ (by decide),
    show Residue.rootExponent 6 = 3 by decide]
  exact (cube_coeff _ 1).trans (congrArg (fun x => x ^ 3) (root_six p))

theorem coeff_eighteen (hd : Decoded U R) (p : Fin 6 → k) :
    PowerSeries.coeff 9 (Z p 18) = p 5 ^ 9 := by
  rw [root_eighteen hd,show 9 = 3*3 by decide,cube_coeff,coeff_six hd,pow_mul]

theorem root_eq (hd : Decoded U R) (p : Fin 6 → k) {n : ℕ}
    (hn : Valid q n)
    (he : PowerSeries.coeff (n / 2) (Z p n) = (q : k) * (Pressure.z n : k)) :
    PowerSeries.coeff (n / Residue.rootExponent n / 2) (Root R p n) =
      Residue.embed k (rhs q n) := by
  rw [← root_spec hd p hn.1 hn.2.1] at he
  have hr : PowerSeries.coeff (n / 2) ((Root R p n)^Residue.rootExponent n) =
      Residue.embed k (rhs q n) := by
    rw [he,rhs,ite_eq_right hn.2.1,map_intCast,Int.cast_mul]
  unfold Residue.rootExponent at *
  split at hr
  next h =>
    have h2 := hn.1.2.2
    rw [show n / 2 = 3 * (n/3/2) by omega,cube_coeff] at hr
    rw [ite_eq_left h]
    exact Residue.cube_eq hr
  next h =>
    rw [ite_eq_right h]
    simpa using hr

def Ratio (p : Fin 6 → k) (q : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 16 → (q ≠ 0 ∨ 3 ≤ n) →
    PowerSeries.coeff n (Z p (2*n)) = (q : k) * (Pressure.z (2*n) : k)

theorem generator_ker (hd : Decoded U R) {p : Fin 6 → k} (hp : p 5 = -q)
    (h : Ratio p q) : rowIdeal R q ≤ RingHom.ker (atP (point p)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨n,hn,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,generator,map_sub,sub_eq_zero,
     root_eval p q hp, map_mul,atP_C, map_pow,atP_X]
  have hz : point p 6 = 1 := rfl
  rw [hz,one_pow,mul_one]
  apply root_eq hd p hn
  have ⟨⟨_,_,_⟩,_,_⟩ := hn
  have hr := h (n/2) (by omega) (by omega) (by omega)
  rwa [show 2*(n/2)=n by omega] at hr

theorem Checks.unit_false (hc : Checks R) (hd : Decoded U R)
    {p : Fin 6 → k} (hq : q = 1 ∨ q = -1) (hp : p 5 = -q) (h : Ratio p q) : False := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, X 6 ^ m ∈ rowIdeal R q := by
    rcases hq with rfl | rfl
    · exact hc.plus
    · exact hc.minus
  have ht := RingHom.mem_ker.mp (generator_ker hd hp h hm)
  rw [map_pow,atP_X,show point p 6 = 1 by rfl, one_pow] at ht
  exact one_ne_zero ht

theorem Checks.zero (hc : Checks R) (hd : Decoded U R)
    {p : Fin 6 → k} (hp : p 5 = 0) (h : Ratio p 0) :
    p 2 = p 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 := by
  have he (f : Poly) (hf : ∃ m : ℕ, f ^ m ∈ rowIdeal R 0) : atP (point p) f = 0 := by
    obtain ⟨m,hm⟩ := hf
    have ht := RingHom.mem_ker.mp (generator_ker hd (p:=p) (by simpa using hp) h hm)
    rw [map_pow] at ht
    by_contra hn
    exact pow_ne_zero m hn ht
  refine ⟨?_,?_,?_,hp⟩
  · have hg := he _ hc.diff
    rw [map_sub,atP_X,atP_X,sub_eq_zero] at hg
    exact hg
  · exact ((atP_X (point p) 2).symm.trans (he _ hc.e))
  · exact ((atP_X (point p) 0).symm.trans (he _ hc.g))

theorem Checks.repeatFinite {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (hc : Checks R) (hd : Decoded U R) (h₃ : ‖(3 : K)‖ < 1) : RepeatFinite K := by
  let _ := residue_char h₃
  intro p a ha
  let x := residue ∘ p
  have he (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 16) :
      residue (a n) = PowerSeries.coeff n (Z x (2*n)) := by
    rw [RepeatWalk.at_initial h₃ ha n hn hm, eval_initial]
  refine ⟨(he 3 (by decide) (by decide)).trans (coeff_six hd x),
    (he 9 (by decide) (by decide)).trans (coeff_eighteen hd x), ?_⟩
  intro θ hθ hp hrows
  have hr (q : ℤ) (hcq : θ = q) (hqn : q ≠ 0 → θ ≠ 0) : Ratio x q := by
    intro n hn hm hq
    rw [← he n hn hm,hrows n hn hm (hq.imp_left hqn),hcq]
  rcases hθ with rfl|rfl|rfl
  · exact hc.zero hd (p:=x) (by simpa [x] using hp) (hr 0 (by simp) (by simp))
  · exact False.elim (hc.unit_false hd (q:=1) (p:=x) (.inl rfl)
      (by simpa [x] using hp) (hr _ (by simp) (by simp)))
  · exact False.elim (hc.unit_false hd (q:=-1) (p:=x) (.inr rfl)
      (by simpa [x] using hp) (hr _ (by simp) (by simp)))

end Turns.Reversal.Poles.Secondary
