import Turns.ReversalRepeat
import Turns.ReversalRepeatScaled
import Turns.ReversalPolesRepeat

/-! # Passing from a midpoint-normalized triple to the second scale

The assumptions are separated into coefficient identities and finite
elimination inputs. Neither assumes a double root, a nonzero second
scale or strict decay at that scale.
-/

noncomputable section

namespace Turns.Reversal.Poles

open Walk Repeated MvPolynomial

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {Q : ℚ} {s : K} {A B D : Mat K}

def repeatTuple (A B D : Mat K) : Fin 6 → K :=
  ![A.trace - 1, B.trace, A.det, B.det, (A*B).trace, (B*D).trace]

/-- The two coefficient identifications use *unscaled* walk and norm
tables. The latter is needed only on the exact double-root slice. -/
def RepeatTables (Q : ℚ) (s : K) (A B D : Mat K) : Prop :=
  ∃ W : ℕ → Row K, IntegralRows W ∧ TensorWalk W ∧ FirstVariation W ∧
    (∀ n : ℕ, 2 ≤ n → (W n).eval₂ (eval (repeatTuple A B D)) ((A-D).det - 1) =
      (Q : K) * Pressure.z (2*n) * s^(2*n)) ∧
    ((A-D).det = 1 → ∃ (N : ℕ → NormRow K) (L V : PowerSeries K),
      TensorNorm N ∧ (∀ n d, ‖(N n).coeff d‖ ≤ 1) ∧ PowerSeries.constantCoeff L = 1 ∧
      (∀ n, PowerSeries.coeff n L = eval (repeatTuple A B D) (N n)) ∧
      V * L = PowerSeries.X * PowerSeries.derivative L ∧
      (∀ n : ℕ, 2 ≤ n → PowerSeries.coeff n V =
        -3 * eval (repeatTuple A B D) ((W n).coeff 0)))

/-- Finite initial forms in the second scale. -/
def InitialForms (p : Fin 6 → integers K) (a : ℕ → integers K) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 16 →
    (a n : K) = -(n : K)/3 * PowerSeries.coeff (2*n)
      (RepeatDegree.ct3 (PowerSeries.coeff n (PowerSeries.logOf
        (RepeatDegree.tensor (p 0 : K) (p 1) (p 2) (p 3) (p 4) (p 5)))))

def RepeatFinite (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K] : Prop :=
  ∀ (p : Fin 6 → integers K) (a : ℕ → integers K), InitialForms p a →
    residue (a 3) = residue (p 5)^3 ∧ residue (a 9) = residue (p 5)^9 ∧
    (∀ θ : ClosedResidue K, (θ = 0 ∨ θ = 1 ∨ θ = -1) →
      residue (p 5) = -θ →
      (∀ n : ℕ, 2 ≤ n → n ≤ 16 → (θ ≠ 0 ∨ 3 ≤ n) →
        residue (a n) = θ * Pressure.z (2*n)) →
      residue (p 2) = residue (p 0) ∧ residue (p 3) = 0 ∧
      residue (p 4) = 0 ∧ residue (p 5) = 0)

omit [CharZero K] [IsUltrametricDist K] in
theorem repeat_radius [IsAlgClosed K] (x : Fin 6 → K) (hx : ∀ i, ‖x i‖ < 1) :
    ∃ ρ : K, ‖ρ‖ < 1 ∧ (∀ i, ‖x i‖ ≤ ‖ρ‖ ^ Repeated.weight i) ∧
      ∃ j, ‖x j‖ = ‖ρ‖ ^ Repeated.weight j := by
  choose q hq using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (positive_weight i)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖q i‖)
    (Finset.univ_nonempty (α := Fin 6))
  refine ⟨q j, ?_, ?_, j, by rw [← hq,norm_pow]⟩
  · apply (pow_lt_one_iff_of_nonneg (norm_nonneg _) (positive_weight j).ne').mp
    rw [← norm_pow,hq]
    exact hx j
  · intro i
    rw [← hq,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hj i (Finset.mem_univ _)) _

omit [CharZero K] [IsUltrametricDist K] in
private theorem RepeatInput.small_tuple (h : RepeatInput Q s A B D) :
    ∀ i, ‖repeatTuple A B D i‖ < 1 := by
  intro i
  fin_cases i
  · exact h.a
  · exact h.b
  · exact h.d
  · exact h.e
  · exact h.g
  · exact h.i

omit [CharZero K] in
private theorem leading_residue {ρ : K} (hρ : ρ ≠ 0) (hs : ‖ρ‖ < 1)
    {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ ‖ρ‖ ^ Repeated.weight i)
    (p : Fin 6 → integers K) (hp : ∀ i, x i = ρ ^ Repeated.weight i * (p i : K))
    {n : ℕ} (f : NormRow K) (hi : ∀ d, ‖f.coeff d‖ ≤ 1)
    (hw : ∀ d ∈ f.support, n ≤ Finsupp.weight Repeated.weight d) :
    ∃ a : integers K, (a : K) = eval (fun i => (p i : K))
      (weightedHomogeneousComponent Repeated.weight n f) ∧
      ‖eval x f / ρ^n - (a : K)‖ < 1 := by
  let g := weightedHomogeneousComponent Repeated.weight n f
  have hg : ∀ d, ‖g.coeff d‖ ≤ 1 := by
    intro d
    rw [show g = weightedHomogeneousComponent _ _ _ by rfl, coeff_weightedHomogeneousComponent]
    split
    · exact hi d
    · simp
  let a := eval (fun i => (p i : K)) g
  refine ⟨⟨a,integral_eval (fun i => (p i).property) g hg⟩,rfl,?_⟩
  have hev : eval x g = ρ^n * a := by
    unfold a
    rw [eval_eq,eval_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hd' := weightedHomogeneousComponent_isWeightedHomogeneous
      (w := Repeated.weight) n f (mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm (d _)] at hd'
    simp only [hp,mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [hd']
    ring
  have hb : ∀ d, ‖(f-g).coeff d‖ ≤ 1 := by
    intro d
    change ‖f.coeff d - g.coeff d‖ ≤ 1
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hi d) (by simpa using hg d))
  have hsupp : ∀ d ∈ (f-g).support, n+1 ≤ Finsupp.weight Repeated.weight d := by
    intro d hd
    have he := mem_support_iff.mp hd
    change f.coeff d - (weightedHomogeneousComponent Repeated.weight n f).coeff d ≠ 0 at he
    rw [coeff_weightedHomogeneousComponent] at he
    split at he
    · simp at he
    · rw [sub_zero] at he
      have := hw d (mem_support_iff.mpr he)
      omega
  have ht := weighted_bound (norm_nonneg _) hs.le hx (f-g) hb hsupp
  rw [map_sub,hev] at ht
  change ‖eval x f / ρ^n - a‖ < 1
  rw [div_sub' (pow_ne_zero _ hρ),norm_div,norm_pow,div_lt_one
    (pow_pos (norm_pos_iff.mpr hρ) _)]
  apply ht.trans_lt
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr hρ) _) hs

private theorem RepeatFinite.classify (h₃ : ‖(3 : K)‖ < 1) (hf : RepeatFinite K)
    {p : Fin 6 → integers K} {a : ℕ → integers K} (ha : InitialForms p a)
    (θ : ClosedResidue K)
    (hθ : ∀ n : ℕ, 2 ≤ n → n ≤ 16 → (θ ≠ 0 ∨ 3 ≤ n) →
      residue (a n) = θ * Pressure.z (2*n)) :
    residue (p 2) = residue (p 0) ∧ residue (p 3) = 0 ∧
    residue (p 4) = 0 ∧ residue (p 5) = 0 := by
  let _ := residue_char h₃
  obtain ⟨h₆,h₁₈,hh⟩ := hf p a ha
  have hc : (3 : ClosedResidue K) = 0 := by
    simpa using CharP.cast_eq_zero (ClosedResidue K) 3
  have h6 : (Pressure.z (2*3) : ClosedResidue K) = -1 := by
    rw [show Pressure.z (2*3) = 11 from Euler.z_table_le_twelve 6 (by decide)]
    norm_num
    linear_combination 4*hc
  have h18 : (Pressure.z (2*9) : ClosedResidue K) = -1 := by
    rw [show Pressure.z (2*9) = 100505204 from Pressure.z_eighteen]
    norm_num
    linear_combination 33501735*hc
  rw [hθ 3 (by decide) (by decide) (.inr le_rfl),h6,mul_neg_one] at h₆
  rw [hθ 9 (by decide) (by decide) (.inr (by decide)),h18,mul_neg_one] at h₁₈
  have hi : residue (p 5) = -θ := by
    rw [h₆]
    apply (frobenius (ClosedResidue K) 3).injective
    rw [frobenius_def,frobenius_def,← pow_mul]
    exact h₆.symm.trans h₁₈
  apply hh θ _ hi hθ
  have h : θ * (θ-1) * (θ+1) = 0 := by
    rw [hi] at h₆
    linear_combination h₆
  rw [mul_eq_zero, mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at h
  exact or_assoc.mp h

private theorem RepeatFinite.reduced (h₃ : ‖(3 : K)‖ < 1) (hf : RepeatFinite K)
    {W : ℕ → Row K} (hi : IntegralRows W) (hw : TensorWalk W)
    {ρ : K} (hρ : ρ ≠ 0) (hs : ‖ρ‖ < 1)
    {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ ‖ρ‖ ^ Repeated.weight i)
    (p : Fin 6 → integers K) (hp : ∀ i, x i = ρ ^ Repeated.weight i * (p i : K))
    {q y : K} (hy : y = 1 ∨ ‖y‖ < 1)
    (hm : ∀ n : ℕ, 2 ≤ n → eval x ((W n).coeff 0) / ρ^n =
      q * Pressure.z (2*n) * y ^ (n-2)) :
    residue (p 2) = residue (p 0) ∧ residue (p 3) = 0 ∧
    residue (p 4) = 0 ∧ residue (p 5) = 0 := by
  choose a ha hb using fun n => leading_residue hρ hs hx p hp _ (hi n 0) (hw.weights n)
  have ha' : InitialForms p a := by
    intro n _ _
    rw [ha, hw]
  have hq : ‖q‖ ≤ 1 := by
    have ht := weighted_bound (norm_nonneg _) hs.le hx _ (hi 2 0) (hw.weights 2)
    have he := hm 2 le_rfl
    rw [show Pressure.z (2*2) = 1 from Euler.z_table_le_twelve 4 (by decide),
      Int.cast_one,mul_one,Nat.sub_self,pow_zero,mul_one] at he
    rw [← he,norm_div,norm_pow,div_le_one (pow_pos (norm_pos_iff.mpr hρ) _)]
    exact ht
  let c : integers K := ⟨q,hq⟩
  let z : integers K := ⟨y,hy.elim (by rintro rfl; simp) (fun h => h.le)⟩
  have he (n : ℕ) (hn : 2 ≤ n) :
      residue (a n) = residue c * Pressure.z (2*n) * (residue z)^(n-2) := by
    rw [← map_intCast (residue (K := K)),← map_mul,← map_pow,← map_mul]
    symm
    rw [← sub_eq_zero,← map_sub,valnorm_lt,← ValuationSubring.subtype_apply,
      map_sub,map_mul,map_mul,map_pow,map_intCast]
    have hh := hb n
    rw [hm n hn] at hh
    exact hh
  rcases hy with hy | hy
  · have hz : z = 1 := Subtype.ext hy
    apply RepeatFinite.classify h₃ hf ha' (residue c)
    intro n hn _ _
    rw [he n hn,hz,map_one,one_pow,mul_one]
  · have hz : residue z = 0 := (valnorm_lt z).mpr hy
    apply RepeatFinite.classify h₃ hf ha' 0
    intro n hn _ h
    have : 3 ≤ n := h.resolve_left (not_not.mpr rfl)
    rw [he n hn,hz,zero_pow (by omega),mul_zero,zero_mul]

private theorem repeat_normalize [IsAlgClosed K] (h₃ : ‖(3 : K)‖ < 1)
    (h : RepeatInput Q s A B D) (hq : Q ≠ 0)
    {W : ℕ → Row K} (hi : IntegralRows W) (hw : TensorWalk W) (hv : FirstVariation W)
    (hm : ∀ n : ℕ, 2 ≤ n → (W n).eval₂ (eval (repeatTuple A B D)) ((A-D).det - 1) =
      (Q : K) * Pressure.z (2*n) * s^(2*n)) :
    (A-D).det = 1 ∧ ∃ ρ : K, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ (s^2/ρ = 1 ∨ ‖s^2/ρ‖ < 1) ∧
      (∀ i, ‖repeatTuple A B D i‖ ≤ ‖ρ‖ ^ Repeated.weight i) ∧
      ∃ j, ‖repeatTuple A B D j‖ = ‖ρ‖ ^ Repeated.weight j := by
  obtain ⟨r,hr,hx,j,hj⟩ := repeat_radius _ h.small_tuple
  have hh := exact_repetition h₃ hi hw.weights hv (norm_nonneg _) hr hx h.J h.small hm
  have hn : (Q : K) ≠ 0 := by exact_mod_cast hq
  have he (n) (h2 : 2 ≤ n) : eval (repeatTuple A B D) ((W n).coeff 0) =
      (Q : K) * Pressure.z (2*n) * s^(2*n) := by
    have he := hm n h2
    rwa [hh,decompose,mul_zero,zero_add] at he
  have hr0 : r ≠ 0 := by
    intro hr0
    have hb := weighted_bound (norm_nonneg _) hr.le hx _ (hi 2 0) (hw.weights 2)
    rw [he 2 le_rfl,show Pressure.z (2*2) = 1 from Euler.z_table_le_twelve 4 (by decide),
      Int.cast_one,mul_one,hr0,norm_zero,zero_pow (by decide)] at hb
    exact (norm_pos_iff.mpr (mul_ne_zero hn (pow_ne_zero _ h.ne))).not_ge hb
  refine ⟨sub_eq_zero.mp hh,?_⟩
  rcases (scale_bound h₃ hi hw.weights hr0 hr.le hx hn he).eq_or_lt with hy | hy
  · have hs : ‖s^2‖ = ‖r‖ := by
      rw [norm_div,div_eq_iff (norm_ne_zero_iff.mpr hr0),one_mul] at hy
      exact hy
    refine ⟨s^2,pow_ne_zero _ h.ne,hs.trans_lt hr,.inl (div_self (pow_ne_zero _ h.ne)),?_,j,?_⟩
    · rwa [hs]
    · rwa [hs]
  · exact ⟨r,hr0,hr,.inr hy,hx,j,hj⟩

omit [CharZero K] in
private theorem repeat_lift {ρ : K} (hρ : ρ ≠ 0)
    {x : Fin 6 → K} (p : Fin 6 → integers K)
    (hp : ∀ i, x i = ρ ^ Repeated.weight i * (p i : K))
    (hd : residue (p 2) = residue (p 0)) (he : residue (p 3) = 0)
    (hg : residue (p 4) = 0) (hi : residue (p 5) = 0) :
    NearLift x ‖ρ‖ := by
  have hr := norm_pos_iff.mpr hρ
  rw [← sub_eq_zero,← map_sub,valnorm_lt] at hd
  change ‖(p 2 : K) - (p 0 : K)‖ < 1 at hd
  refine ⟨?_,?_,?_,?_⟩
  · simp only [hp, Repeated.weight, show (2 : Fin 6) ≠ 3 by decide, show (0 : Fin 6) ≠ 3 by decide,
      ite_false, pow_one,← mul_sub, norm_mul]
    exact mul_lt_of_lt_one_right hr hd
  · rw [hp,norm_mul,norm_pow]
    exact mul_lt_of_lt_one_right (pow_pos hr 2) ((valnorm_lt _).mp he)
  · rw [hp,norm_mul,norm_pow, show Repeated.weight 4 = 1 by decide, pow_one]
    exact mul_lt_of_lt_one_right hr ((valnorm_lt _).mp hg)
  · rw [hp,norm_mul,norm_pow, show Repeated.weight 5 = 1 by decide, pow_one]
    exact mul_lt_of_lt_one_right hr ((valnorm_lt _).mp hi)

theorem RepeatInput.scaled [IsAlgClosed K] (h : RepeatInput Q s A B D)
    (h₃ : ‖(3:K)‖ < 1) (hq : Q ≠ 0) (ht : RepeatTables Q s A B D)
    (hf : RepeatFinite K) : Nonempty (RepeatScaled Q K) := by
  obtain ⟨W,hi,hw,hv,hm,hL⟩ := ht
  obtain ⟨hdet,ρ,hρ,hs,hy,hx,j,hj⟩ := repeat_normalize h₃ h hq hi hw hv hm
  have hr := norm_pos_iff.mpr hρ
  let x := repeatTuple A B D
  let p : Fin 6 → integers K := fun i => ⟨x i / ρ^Repeated.weight i, by
    change ‖x i / ρ^Repeated.weight i‖ ≤ 1
    rw [norm_div,norm_pow,div_le_one (pow_pos hr _)]
    exact hx i⟩
  have hp (i) : repeatTuple A B D i = ρ ^ Repeated.weight i * (p i : K) := by
    change x i = ρ ^ Repeated.weight i * (x i / ρ ^ Repeated.weight i)
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hρ)]
  have he (n) (h2 : 2 ≤ n) : eval (repeatTuple A B D) ((W n).coeff 0) =
      (Q : K) * Pressure.z (2*n) * s^(2*n) := by
    have hh := hm n h2
    rwa [hdet,sub_self,decompose,mul_zero,zero_add] at hh
  have hm' (n) (h2 : 2 ≤ n) : eval (repeatTuple A B D) ((W n).coeff 0) / ρ^n =
      ((Q : K) * (s^2/ρ)^2) * Pressure.z (2*n) * (s^2/ρ)^(n-2) := by
    rw [he n h2,pow_mul,mul_div_assoc,← div_pow]
    have hpow : (s^2/ρ)^n = (s^2/ρ)^2 * (s^2/ρ)^(n-2) := by
      rw [← pow_add,Nat.add_sub_of_le h2]
    rw [hpow]
    ring
  obtain ⟨hd,hE,hG,hI⟩ := RepeatFinite.reduced h₃ hf hi hw hρ hs hx p hp hy hm'
  obtain ⟨N,L,V,hN,hNi,h1,hc,hv',he'⟩ := hL hdet
  have hstrict := tensor_strict_scale h₃ hN hNi hρ hs hx (repeat_lift hρ p hp hd hE hG hI)
    h1 hc hv' (show (Q : K) ≠ 0 by exact_mod_cast hq) (s := s)
    (fun n hn => by rw [he' n hn, he n hn])
  refine ⟨⟨A,B,D,s,⟨ρ,hs.le⟩,p 0,p 1,p 2,p 3,p 4,p 5,_,h.rows,h.ne,h.small,h.diff,hdet,
    hρ,(valnorm_lt _).mpr hs,?_,?_,?_,?_,?_,?_,rfl,hstrict,hd,hE,hG,hI,?_⟩⟩
  · simpa only [show Repeated.weight 0 = 1 by decide,pow_one] using! hp 0
  · simpa only [show Repeated.weight 1 = 1 by decide,pow_one] using! hp 1
  · simpa only [show Repeated.weight 2 = 1 by decide,pow_one] using! hp 2
  · exact hp 3
  · simpa only [show Repeated.weight 4 = 1 by decide,pow_one] using! hp 4
  · simpa only [show Repeated.weight 5 = 1 by decide,pow_one] using! hp 5
  · by_contra! ht
    have hres : ∀ i, residue (p i) = 0 := by
      intro i
      fin_cases i
      · exact ht.1
      · exact ht.2
      · exact hd.trans ht.1
      · exact hE
      · exact hG
      · exact hI
    rw [hp,norm_mul,norm_pow] at hj
    exact hj.not_lt (mul_lt_of_lt_one_right (pow_pos hr _) ((valnorm_lt _).mp (hres j)))

end Turns.Reversal.Poles
