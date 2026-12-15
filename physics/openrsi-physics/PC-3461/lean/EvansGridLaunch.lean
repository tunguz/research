import EvansStart
import EvansLeading
import EvansInverse

/-! Solve the two low-order equations for the actual five columns of
each family. The correction is purely an error-analysis device. -/
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Pack
open Horizon (Jet scaledK innerSystem)
open Horizon.Irregular (pr invK)

theorem inner0 (s : Rate) (q : Horizon.Jet) :
    block (system .inner s) 0 (flatten q) = -flatten (scaledK (k s) q) := by
  funext i
  simp only [block, constant_inner, generator_eq, generator, Pi.neg_apply]

theorem inner1 (s : Rate) (q : Horizon.Jet) (hq : scaledK (k s) q = 0) :
    block (system .inner s) 1 (flatten q) =
      (freqDen .inner:ℝ) • flatten (Arb.C .inner s 0 q) := by
  have hm (i j) : (system .inner s).a i j 1 =
      leading .inner s i j * (denForm .inner 1).eval s +
        (correction .inner i j 0).eval s := by
    change (numForm .inner i j (Fin.succ 0)).eval s = _
    rw [numForm, Form.plus_eval (head_pos _ _ _ _) (tail_pos _ _ _ _), headForm_eq,
      tailForm, Fin.cons_succ]
    rfl
  funext i
  have he : ∑ j, leading .inner s i j * flatten q j = 0 := by
    rw [generator_eq, generator, hq, map_zero, Pi.zero_apply, neg_zero]
  simp only [block, hm, add_mul, sum_add_distrib, correction_sum, Fin.val_zero, zero_add,
    pow_one, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← zero_add ((freqDen .inner:ℝ) * flatten (Arb.C .inner s 0 q) i)]
  congr 1
  calc
    _ = (∑ j, leading .inner s i j * flatten q j) * (denForm .inner 1).eval s := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ = 0 := by rw [he, zero_mul]

theorem block_add (T : System) (l : Fin 20) (u v : Vec) :
    block T l (u+v) = block T l u + block T l v := by
  funext i
  simp only [block, Pi.add_apply, mul_add, sum_add_distrib]

theorem inner_launch (s : Rate) (j : Fin 5) :
    Launch (system .inner s) (initial .inner s j) := by
  let e := Horizon.place (basisColumn j)
  change Launch _ (flatten (pr e))
  have hz := Horizon.Irregular.pr_ker (k s) e
  constructor
  · rw [inner0, hz, map_zero, neg_zero]
  intro u m
  let T := system .inner s
  let F := first T m (flatten (pr e)) u
  let z := unflatten F
  have hp : pr z = 0 := by
    have hu : z = -(scaledK (k s) (unflatten u)) +
        (m:ℝ)⁻¹ • ((freqDen .inner:ℝ) • Arb.C .inner s 0 (pr e)) := by
      rw [← flatter z, show flatten z = F from unflatter F]
      unfold F first T
      conv_lhs => arg 1; lhs; arg 3; rw [← unflatter u]
      rw [inner0, inner1 _ _ hz, ← map_neg, ← map_smul, ← map_smul, ← map_add, flatter]
    rw [hu, map_add, map_neg, Horizon.projector_k, map_smul, map_smul]
    have h : pr (Arb.C .inner s 0 (pr e)) = 0 := by
      have hh := (innerSystem s).project e
      change pr (Horizon.poly (Arb.C .inner s) 0 (pr e)) = 0 at hh
      rwa [Arb.poly_zero] at hh
    rw [h, smul_zero, smul_zero, neg_zero, add_zero]
  let d := invK (k s) z
  refine ⟨flatten d, ?_, ?_⟩
  · have he : scaledK (k s) d = z := ((innerSystem s).inverse z).trans (by rw [hp, sub_zero])
    rw [first, block_add, inner0, he, add_right_comm, show flatten z = F from unflatter F]
    exact add_neg_cancel F
  · rw [flatten_norm]
    have he := Horizon.inverse_bound s z
    rw [← flatten_norm z, show flatten z = F from unflatter F] at he
    exact he

theorem outer_launch (s : Rate) (j : Fin 5) :
    Launch (system .outer s) (initial .outer s j) := by
  have he (v : Vec) : block (system .outer s) 0 v = 0 := by
    funext i
    simp only [block, constant_outer, zero_mul, sum_const_zero, Pi.zero_apply]
  have hz : block (system .outer s) 1 (initial .outer s j) = 0 := by
    funext i
    change ∑ l, (numForm .outer i l 0).eval s * flatten (Arb.outerInitial (basisColumn j) s) l = 0
    simp only [constant_num, generator_eq, generator, LinearMap.neg_apply, Arb.outer_initial_kernel,
      neg_zero, map_zero, Pi.zero_apply]
  refine ⟨he _,fun u m => ⟨0,?_,?_⟩⟩
  · rw [first, he, hz, smul_zero, add_zero]
  · rw [norm_zero]; positivity

theorem launch_ok (b : Side) (s : Rate) (j : Fin 5) :
    Launch (system b s) (initial b s j) := by
  cases b
  · exact inner_launch _ _
  · exact outer_launch _ _

#print axioms inner_launch
#print axioms outer_launch
#print axioms launch_ok
end PC3461.Evans.Pack
