import Turns.ReversalPolesRHSTensor

/-! # Identifying the scaled invariant tensor with its walk-series determinant -/
noncomputable section
namespace Turns.ReversalMixed.RHS

open PowerSeries RepeatDegree Axis Reversal.Poles

variable {S : Type*} [CommRing S]

/-- The variables c, τ and l are respectively the radius, the common
amplitude, and the remainder in twice the last trace. -/
def params (v M B P E Q τ c l : S) : Fin 9 → S :=
  Algebraic.scaled M B (M + τ * P) (τ * E)
    (τ * Q + c * M * B) (l * v + c * M * B) v c

theorem map_params {U : Type*} [CommRing U] (φ : S →+* U)
    (v M B P E Q τ c l : S) :
    φ ∘ params v M B P E Q τ c l =
      params (φ v) (φ M) (φ B) (φ P) (φ E) (φ Q) (φ τ) (φ c) (φ l) := by
  funext i
  fin_cases i <;> simp [params, Algebraic.scaled, Algebraic.params]

theorem chart_params {R : Type*} [CommRing R] (φ : R →+* S)
    (v M B P E Q : R) (τ c l : S) :
    RepeatWalk.input (φ v) 0
      (fun i => c ^ Repeated.weight i * MvPolynomial.eval₂Hom φ ![τ,c,l]
        (Raw.chart v M B P E Q i)) =
      params (φ v) (φ M) (φ B) (φ P) (φ E) (φ Q) τ c l := by
  funext i
  fin_cases i <;> simp [RepeatWalk.input,Repeated.weight,Raw.chart,params,
    Algebraic.scaled,Algebraic.params] <;> ring

variable {K : Type*} [Field K] [CharZero K]

def point (M B ρ ℓ P E Q : K) : Fin 9 → K⟦X⟧ :=
  params (C (2:K)⁻¹) (C M) (C B) (C P) (C E) (C Q) X (X*C ρ) (X*C ℓ)

theorem split_param (M B ρ ℓ P E Q : K) :
    ReversalTensor.invariantTensor
      (params (lift K (2:K)⁻¹) (lift K M) (lift K B) (lift K P) (lift K E) (lift K Q)
        X (X*lift K ρ) (X*lift K ℓ)) px pz =
      (1+px-pz 0)*(1+px-pz 1)*(1+px-pz 2)*tensor M B ρ ℓ P E Q := by
  have hh := congrArg (lift K) (mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0))
  rw [map_mul,map_ofNat,map_one] at hh
  exact Algebraic.split _ _ _ _ _ _ _ _ _ _ _ hh rem_lift

omit [CharZero K] in
private theorem point_map (M B ρ ℓ P E Q : K) :
    PowerSeries.map (nest K) ∘ (ReversalTensor.scalar ∘ point M B ρ ℓ P E Q) =
      transpose (AxisRing K) ∘
        params (lift K (2:K)⁻¹) (lift K M) (lift K B) (lift K P) (lift K E) (lift K Q)
          X (X*lift K ρ) (X*lift K ℓ) := by
  change (⇑((PowerSeries.map (nest K)).comp ReversalTensor.scalar)) ∘
    point M B ρ ℓ P E Q = _
  rw [point]
  erw [map_params (S:=K⟦X⟧) (U:=(Three K)⟦X⟧)
    ((PowerSeries.map (nest K)).comp ReversalTensor.scalar),map_params (S:=(Three K)⟦X⟧)
      (U:=(Three K)⟦X⟧) (transpose (AxisRing K))]
  simp only [RingHom.comp_apply,nest_scalar,transpose_lift,transpose_X,map_mul,map_X,map_C]

theorem nest_point (M B ρ ℓ P E Q : K) :
    PowerSeries.map (nest K) (ReversalTensor.series (point M B ρ ℓ P E Q)) =
      transpose _ ((1+px-pz 0)*(1+px-pz 1)*(1+px-pz 2)*tensor M B ρ ℓ P E Q) := by
  rw [← split_param, ReversalTensor.series]
  erw [ReversalTensor.map_invariant (R:=(Walk.Laurent (K⟦X⟧))⟦X⟧)
         (S:=(Three K)⟦X⟧) (PowerSeries.map (nest K)),
       ReversalTensor.map_invariant (R:=(Three K)⟦X⟧) (S:=(Three K)⟦X⟧)
         (transpose (AxisRing K))]
  congr 1
  · exact point_map M B ρ ℓ P E Q
  · rw [px,transpose_C,map_pow,map_X,map_pow,map_X]
  · exact funext fun i => nest_weight i

theorem log_point (M B ρ ℓ P E Q : K) (n : ℕ) :
    (coeff n (logOf (ReversalTensor.series (point M B ρ ℓ P E Q)))).coeff 0 =
      coeff n (transpose K (projectSeries (logOf (tensor M B ρ ℓ P E Q)))) := by
  rw [← project_normalized_log _ (tensor_one _ _ _ _ _ _ _) (tensor_bond_one _ _ _ _ _ _ _),
    ← nest_point,projectSeries,coeff_mk]
  have he : PowerSeries.map (nest K)
      (logOf (ReversalTensor.series (point M B ρ ℓ P E Q))) =
    logOf (PowerSeries.map (nest K) (ReversalTensor.series (point M B ρ ℓ P E Q))) :=
    RepeatWalk.map_log (R:=Walk.Laurent (PowerSeries K)) (S:=Three K) (nest K) _
      (ReversalTensor.constant_series _)
  erw [← he,coeff_map,RepeatDegree.project_nest]

end Turns.ReversalMixed.RHS
