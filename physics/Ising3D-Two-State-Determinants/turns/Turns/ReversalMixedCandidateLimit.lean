import Turns.ReversalMixedCandidateLift
import Turns.ReversalMixedCandidateRegroup
import Turns.ReversalMixedCoeffFormal
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Uniform decay along a scaled candidate branch

At each deformation order the projected sector is polynomial in the
trace variable. The polynomial degrees may be unbounded. All coefficients
before specializing the deformation are integral, so specialization at
a parameter of norm less than one has a geometric majorant independent
of trace order.
-/
noncomputable section
namespace Turns.ReversalMixed.Match.Lift

open Reversal.Poles Projection.Mixed Implicit PowerSeries Filter Topology
open Reversal.ProjectionMoments.Pole

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {j : Bool} {E r l B P Q : integers K} (D : Lift j E r l B P Q)

omit [CharZero K] in
private theorem ev_subst (p : Tri (integers K)) :
    D.ev (formalSubst D.Bb D.Pp D.Qq p) = subst (Q-1) (P-2) (B-1) p := by
  have h : triLift D.ev (triLift C p) = p := by
    ext i a b
    simp only [triLift,Polynomial.coe_mapRingHom,Polynomial.coeff_map,D.hC]
  rw [formalSubst,RingHom.comp_apply,← triLift_subst,h]
  simp only [map_sub,map_one,map_ofNat,D.hB,D.hP,D.hQ]

def input (m : ℕ) (i : Degree) :=
  PowerSeries.map (formalSubst D.Bb D.Pp D.Qq) (coeffSeries (integers K).subtype m i)

theorem ev_input (m : ℕ) (i : Degree) :
    PowerSeries.map D.ev (D.input m i) = liftRow (integers K).subtype 1 B P 1 Q m i := by
  rw [← coeffSeries_eval _ (integers K).subtype_injective B P Q m i]
  ext1 n
  rw [input,coeff_map,coeff_map,ev_subst,coeff_map]

def layer (m n : ℕ) : PowerSeries (integers K) :=
  ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i.2,
    ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a.2,
      C (D.E'^a.1 * D.l'^b.1 * D.r'^b.2) * slice i.1 (D.input m (a.1,b.1,b.2))

def term (m n p : ℕ) : K :=
  (integers K).subtype (D.t ^ p * coeff n (D.layer m p))

def total (m n : ℕ) : K := ∑' p, D.term m n p

omit [CharZero K] in
private theorem norm_estimate (n : ℕ) (a : integers K) :
    ‖(integers K).subtype (D.t ^ n * a)‖ ≤ ‖(D.t : K)‖^n := by
  rw [map_mul,map_pow,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) a.property

theorem term_bound (m n p : ℕ) :
    ‖D.term m n p‖ ≤ ‖(D.t : K)‖^p := D.norm_estimate p _

variable [CompleteSpace K]

theorem term_summable (m n : ℕ) : Summable (D.term m n) :=
  (summable_geometric_of_lt_one (norm_nonneg _) D.ht).of_norm_bounded (D.term_bound m n)

theorem total_decay (m : ℕ) (hp : ∀ p, Poly (D.layer m p)) :
    Tendsto (D.total m) atTop (𝓝 0) := by
  have h (p : ℕ) : Tendsto (fun n => D.term m n p) atTop (𝓝 0) := by
    obtain ⟨d,hd⟩ := hp p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop d] with n hn
    simp only [term,hd n hn,mul_zero,map_zero]
  unfold total
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := D.term m) (g := fun _ => (0:K))
    (summable_geometric_of_lt_one (norm_nonneg _) D.ht) h
    (Eventually.of_forall (D.term_bound m))

def atom (m n p a b c : ℕ) : K :=
  (integers K).subtype (D.t^(p+(a+(b+c))) * (D.E'^a * D.l'^b * D.r'^c *
    coeff p (coeff n (D.input m (a,b,c)))))

omit [CompleteSpace K] in
theorem atom_bound (m n p a b c : ℕ) :
    ‖D.atom m n p a b c‖ ≤ ‖(D.t : K)‖^(p+(a+(b+c))) :=
  D.norm_estimate _ _

omit [CompleteSpace K] in
theorem atom_hasSum (m n a b c : ℕ) :
    HasSum (fun p => D.atom m n p a b c)
      ((integers K).subtype (Implicit.weight E r l (a,c,b) *
        coeff n (liftRow (integers K).subtype 1 B P 1 Q m (a,b,c)))) := by
  rw [← D.ev_input,coeff_map,map_mul]
  refine ((D.hEv (coeff n (D.input m (a,b,c)))).mul_left
    ((integers K).subtype (Implicit.weight E r l (a,c,b)))).congr_fun fun p => ?_
  rw [atom,← map_mul]
  apply congrArg
  have hw : Implicit.weight E r l (a,c,b) =
      (D.t*D.E')^a * ((D.t*D.r')^c*(D.t*D.l')^b) := by
    rw [← D.hE,← D.hr,← D.hl]
    rfl
  rw [hw,pow_add,pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  ring

omit [CompleteSpace K] in
theorem atom_group (m n d : ℕ) :
    D.term m n d =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i.2,
          ∑ b ∈ Finset.HasAntidiagonal.antidiagonal a.2,
            D.atom m n i.1 a.1 b.1 b.2 := by
  simp only [term,layer,map_sum,Finset.mul_sum,coeff_C_mul,slice_coeff]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun b hb => ?_
  rw [atom,Finset.HasAntidiagonal.mem_antidiagonal.mp hb,
    Finset.HasAntidiagonal.mem_antidiagonal.mp ha,
    Finset.HasAntidiagonal.mem_antidiagonal.mp hi]

theorem rows (m n : ℕ) :
    HasSum (fun i : ℕ × ℕ × ℕ =>
      (integers K).subtype (Implicit.weight E r l i * coeff n
        (liftRow (integers K).subtype 1 B P 1 Q m (i.1,i.2.2,i.2.1)))) (D.total m n) := by
  apply regroup_four (D.atom m n) (D.t : K) D.ht (D.atom_bound m n) (D.atom_hasSum m n)
  exact (D.term_summable m n).hasSum.congr_fun (fun d => (D.atom_group m n d).symm)

end Turns.ReversalMixed.Match.Lift
