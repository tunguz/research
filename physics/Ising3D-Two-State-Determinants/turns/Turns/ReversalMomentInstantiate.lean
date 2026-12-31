import Turns.ReversalMomentSingle
import Turns.ReversalMomentReweight
import Turns.ReversalMomentMonoInitial
import Turns.ReversalMomentRootDef
import Turns.ReversalMomentSwap

/-! # Actual lower-weight moment bounds for the one-axis root

The radius μ controls all inactive marker coefficients, and the two
residue conditions improve the bound even at the bottom of the root.
The scaling by χ is restored after summing the marker series.
-/

noncomputable section
namespace Turns.ReversalMoment.Analytic
open Reversal.Poles PowerSeries

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {x j q p e b γ g : K} {μ : ℝ} {a : Root (D K)} {S : Scale p e b γ}

theorem Realized.initial_norm
    (h : Realized x j q S.P S.E g S.B (Mono.d₂ K) (Mono.d₃ K) μ a) (hμ' : μ < 1) :
    ‖L K (a.scale lift S.χ).a₀ + S.χ^2 * ((2*S.P+4*S.E : integers K) : K)‖ < ‖S.χ‖^2 := by
  obtain ⟨f,hf,hl⟩ := Mono.exists_initial (S.P:K) (S.E:K)
  have hi : Bounded (↑(a.a₀ - f : D K) : (Inact K)⟦X⟧) μ := by
    change Bounded ((a.a₀ : (Inact K)⟦X⟧) - (f : (Inact K)⟦X⟧)) μ
    rw [hf]
    exact h.initial
  have hm := (norm_L_le (f:=a.a₀-f) hi).trans_lt hμ'
  rw [map_sub,hl,sub_neg_eq_add] at hm
  change ‖L K (lift (S.χ^2) * a.a₀) + _‖ < _
  rw [L_lift_mul,← mul_add,norm_mul,norm_pow]
  apply mul_lt_of_lt_one_right (pow_pos S.pos _)
  simpa only [← ValuationSubring.subtype_apply,map_add,map_mul,map_ofNat] using hm

theorem Realized.better
    (h : Realized x j q S.P S.E g S.B (Mono.d₂ K) (Mono.d₃ K) μ a) (hμ' : μ < 1)
    (hp : residue S.P = 0) (he : residue S.E = 0) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Bound (a.scale lift S.χ) (L K) ‖S.χ‖ ε ε := by
  let ε := max μ (max ‖(S.P:K)‖ ‖(S.E:K)‖)
  have heμ : μ ≤ ε := le_max_left _ _
  have heP : ‖(S.P:K)‖ ≤ ε := (le_max_left _ _).trans (le_max_right _ _)
  have heE : ‖(S.E:K)‖ ≤ ε := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε,(norm_nonneg _).trans heP,max_lt hμ' (max_lt ((valnorm_lt _).mp hp)
    ((valnorm_lt _).mp he)),?_⟩
  apply Bound.scale _ lift L_lift_mul
  exact bound (h.small ε heμ heP heE) (h.b₁.mono heμ) (h.b₂.mono heμ)

def Realized.root (h : Realized x j q S.P S.E g S.B (Mono.d₂ K) (Mono.d₃ K) μ a)
    (hμ : 0 ≤ μ) (hμ' : μ < 1) : SingleRoot S where
  R := D K
  η := a.scale lift S.χ
  L := L K
  primary := ⟨μ,hμ,hμ',(bound h.b₀ h.b₁ h.b₂).scale lift L_lift_mul S.χ⟩
  improved := h.better hμ'
  initial := h.initial_norm hμ'

theorem sum_ordered (h : Realized x j q p e g b (Mono.d₂ K) (Mono.d₃ K) μ a)
    (hμ : 0 ≤ μ) (hμ' : μ < 1) (χ : K) (k : ℕ) :
    (∑' m, χ^(k+1) * ∑' t, (catalan (k/2+t):K) * entry (term a k t) m) =
        lower (a.scale lift χ) (L K) k := by
  rw [tsum_mul_left,scale_lower a lift L_lift_mul,interchange hμ hμ' h.b₀ h.b₁ h.b₂ k]
  congr 1
  apply tsum_congr
  intro t
  simp only [lowerRow,term,show k/2+1+t-1=k/2+t by omega]

end Turns.ReversalMoment.Analytic
