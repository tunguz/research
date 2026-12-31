import Turns.ReversalMomentMonoBound
import Turns.ReversalMomentResidueSingleDefs

/-! # The projected initial term at the third pole

The signed root before the higher corrections is concentrated in
marker degree one. Its inactive coefficient is evaluated exactly by
the two independent degree-one axes.
-/

noncomputable section
namespace Turns.ReversalMoment.Mono

open PowerSeries Filter Cone.SingleFace Analytic

variable {K : Type} [NormedField K] [IsUltrametricDist K]

def initialCoeff (p e : K) : Inact K :=
  let ι := algebraMap K (Inact K);
  -(2*ι p+8*ι e) + ι e * (d₂ K+d₃ K)

omit [IsUltrametricDist K] in
theorem initialCoeff_zero (p e : K) :
    (initialCoeff p e).coeff 0 = -(2*p+4*e) := by
  have map_eq (a : K) :
      algebraMap K (Inact K) a = AddMonoidAlgebra.single 0 a := rfl
  rw [initialCoeff]
  dsimp only
  rw [← map_ofNat (algebraMap K (Inact K)) 2, ← map_ofNat (algebraMap K (Inact K)) 8,
    ← map_mul,← map_mul,← map_add,← map_neg,map_eq,map_eq,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,AddMonoidAlgebra.coeff_single_zero_mul,AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,d₂_entry,d₃_entry]
  ring

omit [IsUltrametricDist K] in
theorem initial_eq (p e : K) :
    -(2*marker (algebraMap K (Inact K)) p + 8*marker (algebraMap K (Inact K)) e) +
      marker (algebraMap K (Inact K)) e * (C (d₂ K)+C (d₃ K)) =
        C (initialCoeff p e) * X := by
  simp only [initialCoeff,marker,map_add,map_mul,map_neg,map_ofNat]
  ring

omit [IsUltrametricDist K] in
theorem initial_decays (p e : K) : Decays (C (initialCoeff p e) * X) := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 1] with n hn i
  rw [coeff_C_mul,coeff_X,ite_eq_right (by omega),mul_zero]
  simpa using hε

omit [IsUltrametricDist K] in
theorem initial_sum (p e : K) :
    (∑' n : ℕ, (coeff n (C (initialCoeff p e) * X)).coeff 0) = -(2*p+4*e) := by
  rw [tsum_eq_single 1]
  · rw [coeff_C_mul,coeff_X,ite_eq_left rfl,mul_one,initialCoeff_zero]
  · intro n hn
    rw [coeff_C_mul,coeff_X,ite_eq_right (by omega),mul_zero]
    simp

variable [CompleteSpace K]

theorem L_initial (p e : K) (f : D K)
    (hf : (f : (Inact K)⟦X⟧) =
      -(2*marker (algebraMap K (Inact K)) p + 8*marker (algebraMap K (Inact K)) e) +
        marker (algebraMap K (Inact K)) e * (C (d₂ K)+C (d₃ K))) :
    L K f = -(2*p+4*e) := by
  change (∑' n : ℕ, (coeff n (f : (Inact K)⟦X⟧)).coeff 0) = _
  rw [hf,initial_eq,initial_sum]

theorem exists_initial (p e : K) :
    ∃ f : D K, (f : (Inact K)⟦X⟧) =
      -(2*marker (algebraMap K (Inact K)) p + 8*marker (algebraMap K (Inact K)) e) +
        marker (algebraMap K (Inact K)) e * (C (d₂ K)+C (d₃ K)) ∧
      L K f = -(2*p+4*e) := by
  let f : D K := ⟨C (initialCoeff p e) * X,initial_decays p e⟩
  exact ⟨f, (initial_eq p e).symm, L_initial p e f (initial_eq p e).symm⟩

end Turns.ReversalMoment.Mono
