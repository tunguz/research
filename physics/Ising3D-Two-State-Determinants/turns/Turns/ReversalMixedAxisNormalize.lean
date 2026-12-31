import Turns.ReversalMixedAxisActual

/-!
# Simultaneous axis normalization and regularity

Extend the coefficient ring by inverting τ. Only the positive-phase
amplitude d uses this extension. The projected negative-phase logarithm
still comes from the original ring in every perturbation degree.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Finset
variable {R K A : Type*} [CommRing R] [CommRing K] [CommRing A]

def base (E B l Q : S R) (z : R⟦X⟧ × S R) :=
  axisC Y E B l (lift z.1) Q + axisD Y E B l (lift z.1) Q * (E*z.2)

theorem base_reduction {E l : S R} (hE : constantCoeff E = 0)
    (hl : constantCoeff l = 0) (B Q : S R) (z : R⟦X⟧ × S R) :
    constantCoeff (base E B l Q z) = -X := by
  simp [base,axisC,Y,tau,inactiveH,inactiveF,hE,hl]

theorem base_unit (ι : R⟦X⟧ →+* K) (hu : IsUnit (ι X))
    {E l : S R} (hE : constantCoeff E = 0) (hl : constantCoeff l = 0)
    (B Q : S R) (z : R⟦X⟧ × S R) :
    IsUnit (PowerSeries.map ι (base E B l Q z)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
    coeff_map,coeff_zero_eq_constantCoeff_apply,base_reduction hE hl,map_neg]
  exact hu.neg

/-- After applying any further map (in particular, adjoining V and its inverse),
the product underlying the marked logarithm is exactly the normalized tensor. -/
theorem normalized (ι : R⟦X⟧ →+* K) {E B l Q : S R} {z : R⟦X⟧ × S R}
    (hz : solution E B l Q z) {d : K⟦X⟧}
    (hd : PowerSeries.map ι (base E B l Q z) * d =
      -PowerSeries.map ι (axisD Y E B l (lift z.1) Q))
    (ψ : K⟦X⟧ →+* A) (V U : A) (hvu : V*U = 1) :
    let σ := ψ.comp (PowerSeries.map ι)
    tensor (σ Y) (σ E) (σ B) (σ l) (σ (lift z.1)) (σ Q) V U =
      σ (base E B l Q z) * ((1-ψ d*V)*(1-σ (E*z.2)*U)) := by
  intro σ
  let p := lift z.1
  let D := axisD Y E B l p Q
  let C := axisC Y E B l p Q
  let a := axisA Y E l p Q
  have hmD : axisD (σ Y) (σ E) (σ B) (σ l) (σ p) (σ Q) = σ D := by
    simp only [D,axisD,inactiveH,inactiveF,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat]
  have hmC : axisC (σ Y) (σ E) (σ B) (σ l) (σ p) (σ Q) = σ C := by
    simp only [C,axisC,inactiveH,inactiveF,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat]
  have hma : axisA (σ Y) (σ E) (σ l) (σ p) (σ Q) = σ a := by
    simp only [a,axisA,inactiveH,inactiveF,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat]
  have hq : E*D*z.2^2+C*z.2+a = 0 := hz
  have hq' := congrArg σ hq
  simp only [map_mul,map_pow,map_add,map_zero] at hq'
  have hbase : σ (base E B l Q z) = σ C + σ D*(σ E*σ z.2) := by
    rw [base,map_add,map_mul,map_mul]
  have hn : σ (base E B l Q z) * ψ d = -σ D := by
    have hh := congrArg ψ hd
    rw [map_mul,map_neg] at hh
    exact hh
  rw [tensor_eq _ _ _ _ _ _ _ _ hvu, hmD,hmC,hma, factor _ _ _ _ _ V U hq' hvu,
    ← hbase, map_mul σ E z.2, ← mul_assoc]
  congr 1
  rw [mul_sub,mul_one,← mul_assoc,hn,neg_mul,sub_neg_eq_add]

variable [Algebra ℚ R] [Algebra ℚ K]

/-- At the regular solution for P, after normalizing by the phase-independent
factor, every coefficient of Ξ(log R) comes from a τ-regular series. -/
theorem axis_regular (ι : R⟦X⟧ →+* K) (hu : IsUnit (ι X))
    {E l : S R} (hE : constantCoeff E = 0) (hl : constantCoeff l = 0)
    (B Q : S R) :
    ∃ (z : R⟦X⟧ × S R) (d : K⟦X⟧), solution E B l Q z ∧
      PowerSeries.map ι (base E B l Q z) * d =
        -PowerSeries.map ι (axisD Y E B l (lift z.1) Q) ∧
      ∀ n N : ℕ, n ≤ N →
        ∑ m ∈ range (N+1), coeff n
          (project (coeff m (logOf (marked d (PowerSeries.map ι (E*z.2)))))) =
            ι (coeff n (-logOf (1-E*z.2))) := by
  obtain ⟨z,hz,_⟩ := solve_tensor E B l Q hE hl
  obtain ⟨w,hw⟩ := (base_unit ι hu hE hl B Q z).exists_right_inv
  refine ⟨z,w*(-PowerSeries.map ι (axisD Y E B l (lift z.1) Q)),hz,?_,?_⟩
  · rw [← mul_assoc,hw,one_mul]
  · exact project_log ι _ (E*z.2) (by rw [map_mul,hE,zero_mul])

end Turns.ReversalMixed.Axis
