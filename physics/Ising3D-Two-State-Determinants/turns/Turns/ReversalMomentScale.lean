import Turns.ReversalMomentBound
import Turns.ReversalPolesScale

/-!
# Second normalization of the last pole

The weights of p, e, b, γ are 2, 2, 1, 2. Only the extraction of
a square root requires algebraic closure. There is no discretization
or lower bound on nonzero valuations.
-/

noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure Scale (p e b γ : K) where
  χ : K
  pos : 0 < ‖χ‖
  small : ‖χ‖ < 1
  P : integers K
  E : integers K
  B : integers K
  G : integers K
  hp : p = χ ^ 2 * (P : K)
  he : e = χ ^ 2 * (E : K)
  hb : b = χ * (B : K)
  hγ : γ = χ ^ 2 * (G : K)
  active : residue P ≠ 0 ∨ residue E ≠ 0 ∨ residue B ≠ 0 ∨ residue G ≠ 0

private theorem normalize {χ x : K} (hχ : 0 < ‖χ‖) (hx : ‖x‖ ≤ ‖χ‖) :
    ∃ P : integers K, x = χ * (P : K) ∧ (‖x‖ = ‖χ‖ → residue P ≠ 0) := by
  let P : integers K := ⟨x / χ, show ‖x / χ‖ ≤ 1 by rw [norm_div, div_le_one hχ]; exact hx⟩
  refine ⟨P, (mul_div_cancel₀ x (norm_pos_iff.mp hχ)).symm, ?_⟩
  intro h h0
  have hh : ‖x / χ‖ < 1 := (valnorm_lt P).mp h0
  rw [norm_div, h, div_self hχ.ne'] at hh
  exact lt_irrefl _ hh

theorem exists_scale [IsAlgClosed K] {p e b γ : K}
    (hp : ‖p‖ < 1) (he : ‖e‖ < 1) (hb : ‖b‖ < 1) (hγ : ‖γ‖ < 1)
    (hne : ¬ (p = 0 ∧ e = 0 ∧ b = 0 ∧ γ = 0)) : Nonempty (Scale p e b γ) := by
  classical
  let S : Finset K := {p,e,b^2,γ}
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image S norm ⟨p, by simp [S]⟩
  have h₁ : ‖p‖ ≤ ‖d‖ := hmax p (by simp [S])
  have h₂ : ‖e‖ ≤ ‖d‖ := hmax e (by simp [S])
  have h₃ : ‖b‖^2 ≤ ‖d‖ := by rw [← norm_pow]; exact hmax (b^2) (by simp [S])
  have h₄ : ‖γ‖ ≤ ‖d‖ := hmax γ (by simp [S])
  have hd₀ : 0 < ‖d‖ := by
    by_contra! h
    apply hne
    refine ⟨norm_le_zero_iff.mp (h₁.trans h), norm_le_zero_iff.mp (h₂.trans h),
      norm_le_zero_iff.mp ?_, norm_le_zero_iff.mp (h₄.trans h)⟩
    nlinarith
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  have hd₁ : ‖d‖ < 1 := by
    rcases hd with rfl|rfl|rfl|rfl
    · exact hp
    · exact he
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by decide)
    · exact hγ
  obtain ⟨χ,hχ⟩ := IsAlgClosed.exists_pow_nat_eq d (show 0 < 2 by decide)
  have hχn : ‖χ‖ ^ 2 = ‖d‖ := by rw [← norm_pow,hχ]
  have hχ₀ : 0 < ‖χ‖ := by nlinarith [norm_nonneg χ]
  have hχ₁ : ‖χ‖ < 1 := by nlinarith
  obtain ⟨P,hP,hP'⟩ := normalize hd₀ h₁
  obtain ⟨E,hE,hE'⟩ := normalize hd₀ h₂
  obtain ⟨B,hB,hB'⟩ := normalize (x := b) hχ₀ (by nlinarith)
  obtain ⟨G,hG,hG'⟩ := normalize hd₀ h₄
  refine ⟨⟨χ,hχ₀,hχ₁,P,E,B,G,by rw [hχ]; exact hP,by rw [hχ]; exact hE,
    hB,by rw [hχ]; exact hG,?_⟩⟩
  rcases hd with h|h|h|h
  · exact .inl (hP' (by rw [h]))
  · exact .inr (.inl (hE' (by rw [h])))
  · rw [h,norm_pow] at hχn
    exact .inr (.inr (.inl (hB' (by nlinarith [norm_nonneg b]))))
  · exact .inr (.inr (.inr (hG' (by rw [h]))))

variable {R : Type*} [CommRing R] {A : Root R} {L : R →+ K}
variable {ρ μ : ℝ}

theorem Bound.at_one [CompleteSpace K] (hb : Bound A L ρ μ 1)
    (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hμ' : μ < 1) :
    ‖lower A L 1 - L A.a₀‖ < ρ ^ 2 := by
  have h₀ : lowerRow A L 1 0 = L A.a₀ := by
    norm_num [lowerRow, Root.polynomial]
  rw [← h₀]
  have hsum := hb.hasSum hρ.le hμ hμ' zero_le_one le_rfl 1
  have hsub : HasSum (fun h => lowerRow A L 1 (h+1)) (lower A L 1 - lowerRow A L 1 0) := by
    rw [hasSum_nat_add_iff]
    simpa [sub_add_cancel,add_sub_cancel] using hsum
  apply Leading.norm_sum_lt (pow_pos hρ _) hsub
  intro h
  exact (hb.geometric hρ.le hμ hμ'.le zero_le_one le_rfl 1 _).trans_lt
    (mul_lt_of_lt_one_right (pow_pos hρ _) (pow_lt_one₀ hμ hμ' (by omega)))

variable {p e b γ : K}

theorem Scale.kill_upper (S : Scale p e b γ) {k : ℕ} {x : integers K} {y : K}
    (heq : y + S.χ ^ (k+2) * (x : K) = 0) (hlt : ‖y‖ < ‖S.χ‖ ^ (k+2)) :
    residue x = 0 := by
  rw [valnorm_lt]
  rw [eq_neg_of_add_eq_zero_left heq, norm_neg, norm_mul, norm_pow] at hlt
  exact lt_of_mul_lt_mul_left (by simpa using hlt : ‖S.χ‖ ^ (k+2) * ‖(x : K)‖ <
    ‖S.χ‖ ^ (k+2) * 1) (pow_nonneg S.pos.le _)

private theorem norm_sub_le_max (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [norm_neg,sub_eq_add_neg] using norm_add_le_max x (-y)

theorem Scale.first [CompleteSpace K] (S : Scale p e b γ)
    (hb : Bound A L ‖S.χ‖ μ 1) (hμ : 0 ≤ μ) (hμ' : μ < 1)
    (hA : ‖L A.a₀ + S.χ^2 * ((2*S.P + 4*S.E : integers K) : K)‖ < ‖S.χ‖^2)
    {x : integers K} (heq : lower A L 1 + S.χ ^ 3 * (x : K) = 0) :
    2 * residue S.P + 4 * residue S.E = 0 := by
  have hL : ‖lower A L 1‖ < ‖S.χ‖^2 := by
    rw [eq_neg_of_add_eq_zero_left heq, norm_neg, norm_mul, norm_pow, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) x.property).trans_lt
      (mul_lt_of_lt_one_right (pow_pos S.pos _) S.small)
  have ha : ‖L A.a₀‖ < ‖S.χ‖^2 := by
    have h := (norm_sub_le_max _ _).trans_lt (max_lt hL (hb.at_one S.pos hμ hμ'))
    rwa [sub_sub_cancel] at h
  have h := (norm_sub_le_max _ _).trans_lt (max_lt hA ha)
  rw [add_sub_cancel_left, norm_mul, norm_pow] at h
  let y : integers K := 2*S.P + 4*S.E
  have hy : residue y = 0 := (valnorm_lt y).mpr
    (lt_of_mul_lt_mul_left (by simpa only [mul_one, y] using h : ‖S.χ‖^2 * ‖(y : K)‖ < ‖S.χ‖^2 * 1)
      (sq_nonneg _))
  simpa [y, map_ofNat] using hy

end Turns.ReversalMoment
