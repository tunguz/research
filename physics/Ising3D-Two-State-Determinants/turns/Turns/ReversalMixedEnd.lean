import Turns.ReversalMixedBranches
import Turns.ReversalMixedWalkMatrix
import Turns.ReversalPolesInputs

/-!
# Exact exclusion of both mixed branches

The finite contradiction applies directly to Laurent matrix moments.
The final statement also performs branch selection over a separated
valuation ring, conditioned on the projected principal-coefficient data.
-/
noncomputable section
namespace Turns.ReversalMixed
open Walk Reversal.Poles

variable {R k F : Type*} [CommRing R] [Field k] [CharP k 3] [Field F] [CharZero F]
variable {c : ℚ} {s : F} {U V W : Mat F}

theorem rows_fit (ι : R →+* F) {j : Bool} {K r l : R}
    (hparams : Walks.inputs U V W = Walks.params j (ι K) (ι r) (ι l))
    (h : Rows c s U V W) : RowFit ι j K r l := by
  have hrow (n : ℕ) (hn : used n) :
      ι (Walks.row j n K r l) = (c:F)*(Pressure.z (2*n):F)*s^(2*n) := by
    rw [Walks.map_row]
    apply mul_left_cancel₀ (by norm_num : (6:F) ≠ 0)
    rw [← Walks.moment_row hparams hn]
    exact (h _ (by unfold used at hn; omega)).trans (by ring)
  have hz : Pressure.z 4 = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast,Pressure.coeff_four]
    norm_num
  refine ⟨s^2, fun n hn => ?_⟩
  rw [hrow _ hn,hrow _ (by decide),show 2*2 = 4 by rfl,hz,Int.cast_one,mul_one]
  have hs : s^(2*n) = s^4*(s^2)^(n-2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    unfold used at hn
    omega
  rw [hs]
  ring

/-- No choice of the common field scale, including a scale of
arbitrarily small nonzero valuation, can make the branch a solution. -/
theorem no_branch_rows [PreValuationRing R] (φ : R →+* k) (ι : R →+* F)
    (hi : Function.Injective ι) (j : Bool) (K r l : R) (hr : r ≠ 0)
    (hK : φ K = 0) (hr₀ : φ r = 0) (hl : φ l = 0)
    (hparams : Walks.inputs U V W = Walks.params j (ι K) (ι r) (ι l)) :
    ¬ Rows c s U V W :=
  fun h => no_rows φ ι hi (mixedWalkForms φ) j K r l hr hK hr₀ hl (rows_fit ι hparams h)

/-- Invariants of twice the blocks, in the repeated-root chart at M=1. -/
def branchCoords (E B p q r l : R) : Walks.Inputs R :=
  ⟨2*(1+r), 2*r*B, 2*(r-1), 4*r*(1+p), 4*r^2*E, 2*(r-1)^2,
    4*r*(q+r*B), 2*(r^2-1)-4*r*p, 2*r*(l+2*r*B)⟩

theorem branch_params {j : Bool} {u E B p q r l : R}
    (h : Branch j u r p q B) (he : 2*E = u*(u-1)) :
    branchCoords E B p q r l = Walks.params j (u-1) r l := by
  obtain ⟨hp,hq,hB⟩ := h
  unfold branchCoords Walks.params
  dsimp only
  rw [show 1+(u-1)=u by ring,← hB,← hq,hp]
  congr 1 <;> first | ring1 | linear_combination 2*r^2*he

omit [CharZero F] in
theorem branch_map (ι : R →+* F) {j : Bool} {u B p q r : R}
    (h : Branch j u r p q B) : Branch j (ι u) (ι r) (ι p) (ι q) (ι B) := by
  obtain ⟨hp,hq,hB⟩ := h
  cases j <;> simpa [Branch,map_ofNat] using
    And.intro (congrArg ι hp) (And.intro (congrArg ι hq) (congrArg ι hB))

theorem mixed_exclusion [IsDomain R] [CharZero R] [PreValuationRing R]
    {I : Ideal R} [IsHausdorff I R]
    (φ : R →+* k) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (ι : R →+* F) (hi : Function.Injective ι)
    {u E ρ P Q B l : R} (hu : φ u = 1) (he : 2*E = u*(u-1))
    (hr : φ ρ = 0) (hn : ρ ≠ 0) (hl : φ l = 0)
    (hP : φ P = 2) (hQ : φ Q = 1) (hB : φ B = 1)
    {f : PowerSeries R} (h : PrincipalData φ I u ρ P Q B f)
    (hc : Walks.inputs U V W = branchCoords (ι E) (ι B) (ι (E*P)) (ι (E*Q)) (ι ρ) (ι l)) :
    ¬ Rows c s U V W := by
  obtain ⟨j,hb⟩ := force_branch φ units hu he hr hn hP hQ hB h
  apply no_branch_rows φ ι hi j (u-1) ρ l hn (by rw [map_sub,hu,map_one,sub_self]) hr hl
  rw [hc,map_sub,map_one]
  exact branch_params (branch_map ι hb)
    (by simpa only [map_mul,map_ofNat,map_sub,map_one] using congrArg ι he)

end Turns.ReversalMixed
