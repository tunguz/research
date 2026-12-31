import Mathlib.Analysis.Normed.Ring.Lemmas
import Turns.PrecisionUniform
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Evaluating the slow parameter

Every integer power series converges at a strictly small element of a
complete ultrametric field. We need its ring homomorphism and the regrouping
of the three slow degrees on the axes into a single total degree.
-/

noncomputable section
namespace Turns.Precision

open PowerSeries Filter Topology Finset IsUltrametricDist

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {δ : F}

/-- Integer weights may be chosen independently on each index. -/
theorem summable_small {ι : Type*} {p : ι → ℕ} (hd : ‖δ‖ < 1)
    (hp : Tendsto p cofinite atTop) (a : ι → ℤ) :
    Summable (fun i => (a i : F) * δ ^ p i) := by
  classical
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg δ) hd).comp hp
  have hf := eventually_cofinite.mp (ht.eventually_lt_const hε)
  refine ⟨hf.toFinset, ?_⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | @insert i s hi ih =>
    rw [Finset.disjoint_insert_left]
    rintro ⟨he,hs⟩
    rw [Finset.sum_insert hi]
    have hin : ‖δ‖ ^ p i < ε := not_not.mp (mt (hf.mem_toFinset (a := i)).mpr he)
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ (ih hs))
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_intCast_le_one F _)).trans_lt hin

private def term (δ : F) (A : ℤ⟦X⟧) (n : ℕ) : F := ↑(coeff n A) * δ ^ n

private theorem terms (hd : ‖δ‖ < 1) (A : ℤ⟦X⟧) : Summable (term δ A) :=
  summable_small hd (p := id) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) (fun n => coeff n A)

private theorem terms_mul (hd : ‖δ‖ < 1) (A B : ℤ⟦X⟧) :
    Summable (fun p : ℕ × ℕ => term δ A p.1 * term δ B p.2) := by
  have h : Tendsto (fun p : ℕ × ℕ => p.1+p.2) cofinite atTop := by
    refine tendsto_atTop.mpr fun N => eventually_cofinite.mpr ?_
    apply ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset
    rintro ⟨i,j⟩ h
    change ¬ N ≤ i+j at h
    exact ⟨show i < N by omega, show j < N by omega⟩
  have he := summable_small hd h (fun p => coeff p.1 A * coeff p.2 B)
  simp only [Int.cast_mul, pow_add] at he
  simpa only [term, mul_mul_mul_comm (↑(coeff _ A) : F) (δ ^ _) _ _] using he

/-- Evaluation into F, without a linear-topology assumption on F. -/
def evalSmall (hd : ‖δ‖ < 1) : ℤ⟦X⟧ →+* F where
  toFun A := ∑' n, term δ A n
  map_zero' := by simp [term]
  map_one' := by
    rw [tsum_eq_single 0]
    · simp [term]
    · intro n hn
      simp [term, coeff_one, hn]
  map_add' A B := by
    rw [← (terms hd A).tsum_add (terms hd B)]
    simp [term, add_mul]
  map_mul' A B := by
    rw [(terms hd A).tsum_mul_tsum_eq_tsum_sum_antidiagonal (terms hd B) (terms_mul hd A B)]
    refine tsum_congr fun n => ?_
    simp only [term, coeff_mul, Int.cast_sum, Int.cast_mul, sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]

theorem hasSum_evalSmall (hd : ‖δ‖ < 1) (A : ℤ⟦X⟧) :
    HasSum (fun d => ((coeff d A : ℤ) : F) * δ ^ d) (evalSmall hd A) :=
  (terms hd A).hasSum

theorem evalSmall_X (hd : ‖δ‖ < 1) : evalSmall hd X = δ := by
  change ∑' n, term δ X n = δ
  rw [tsum_eq_single 1]
  · simp [term]
  · intro n hn
    simp [term, coeff_X, hn]

theorem evalSmall_two (hd : ‖δ‖ < 1) :
    evalSmall hd (mk fun _ => (2 : ℤ)) = 2 / (1-δ) := by
  have he : (mk fun _ => (2 : ℤ)) * (1 - X) = (2 : ℤ⟦X⟧) := by
    ext n
    rw [show (2 : ℤ⟦X⟧) = 1 + 1 from one_add_one_eq_two.symm]
    cases n <;> simp [mul_sub, coeff_succ_mul_X]
  have hn : 1 - δ ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h,norm_one] at hd; exact lt_irrefl _ hd)
  rw [eq_div_iff hn]
  have hm := congrArg (evalSmall hd) he
  rwa [map_mul, map_sub, map_one, evalSmall_X, map_ofNat] at hm

/-- Evaluation of a threefold product, using the three individual degrees. -/
theorem eval_prod {R : Type*} [CommRing R] (hd : ‖δ‖ < 1)
    (ℓ : R →+ ℤ) (p : Fin 3 → R⟦X⟧) (A : ℤ⟦X⟧)
    (he : ∀ n, coeff n A = ℓ (coeff n (∏ j, p j))) :
    HasSum (fun d : Fin 3 → ℕ => (ℓ (∏ j, coeff (d j) (p j)) : F) * δ ^ (∑ j, d j))
      (evalSmall hd A) := by
  classical
  let w (d : Fin 3 → ℕ) := ∑ j, d j
  have hw : Tendsto w cofinite atTop := by
    refine tendsto_atTop.mpr fun N => eventually_cofinite.mpr ?_
    have hf : {d : Fin 3 → ℕ | ∀ j, d j ∈ Set.Iio N}.Finite :=
      Set.Finite.pi' (fun _ => Set.finite_Iio N)
    apply hf.subset
    intro d h j
    change ¬ N ≤ ∑ i, d i at h
    exact lt_of_le_of_lt (single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_univ j))
      (lt_of_not_ge h)
  let f (d : Fin 3 → ℕ) := (ℓ (∏ j, coeff (d j) (p j)) : F) * δ ^ w d
  have hz : Summable f := summable_small hd hw (fun d => ℓ (∏ j, coeff (d j) (p j)))
  apply hz.hasSum_iff.mpr
  apply (hz.hasSum.tsum_fiberwise w).unique
  refine (hasSum_evalSmall hd A).congr_fun fun n => ?_
  let e : ↥(finsuppAntidiag (univ : Finset (Fin 3)) n) ≃ ↥(w ⁻¹' {n}) :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite (fun a => by
      simp [mem_finsuppAntidiag,w])
  rw [← e.tsum_eq, he n, PowerSeries.coeff_prod, map_sum, Int.cast_sum, sum_mul]
  symm
  change _ = ∑' d : ↥(finsuppAntidiag (univ : Finset (Fin 3)) n), f (⇑d.val)
  rw [Finset.tsum_subtype _ (fun v : Fin 3 →₀ ℕ => f ⇑v)]
  refine sum_congr rfl fun d hd' => ?_
  rw [← (mem_finsuppAntidiag.mp hd').1]

end Turns.Precision
