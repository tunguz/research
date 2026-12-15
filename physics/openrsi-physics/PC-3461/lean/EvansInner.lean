import EvansConstruct

/-! The last stationary component of the horizon polynomial is fixed
by solvability one order ahead. This agrees with the stopping convention
in the interval calculation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace PC3461.Evans.Horizon
open Irregular

private theorem final_degree {d : ℕ} {T : ℝ → Jet}
    (h : ∃ q : Fin (d+1) → Jet, T = poly q) (u : Jet) :
    ∃ q : Fin (d+1) → Jet, (fun t => T t + t^d • u) = poly q := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨fun i => q i + if i = Fin.last d then u else 0, ?_⟩
  funext t
  simp only [poly,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fin.val_last]

private theorem final_equation {S : Irregular} {n : ℕ} {R T : ℝ → Jet}
    (he : S.Equation (n+1) (-T) R) (u : Jet) (hu : scaledK S.k u = 0) :
    S.Equation (n+1) (-(fun t => T t + t^(n+1) • u))
      (fun t => R t + S.C t u + S.f t • (-((radius*((n:ℝ)+1)) • u))) := by
  intro t ht
  obtain ⟨he₁,he₂⟩ := he t ht
  have ha : HasDerivAt (fun t : ℝ => t^(n+1) • u) ((((n:ℝ)+1)*t^n) • u) t := by
    simpa only [Nat.cast_succ,Nat.add_sub_cancel,mul_one,Pi.pow_apply] using!
      (((hasDerivAt_id' t).pow (n+1)).smul_const u)
  have hdr := he₁.hasDerivAt.sub ha
  rw [show -(fun t => T t + t^(n+1) • u) =
    -T - (fun t => t^(n+1) • u) by funext x; simp only [Pi.neg_apply, Pi.sub_apply]; abel]
  refine ⟨hdr.differentiableAt, ?_⟩
  rw [hdr.deriv, smul_sub,he₂, Pi.sub_apply]
  simp only [map_smul,map_sub,hu,smul_zero,pow_succ]
  module

theorem finished_trials (x : Jet) (n : ℕ) :
    ∃ G V : Rate → ℝ → Jet, PF G ∧ PF V ∧
      (∀ s, (innerSystem s).Equation (n+1) (-(V s)) (G s)) ∧
      (∀ s, V s 0 = pr x) ∧ (∀ s, ∃ q : Fin (n+2) → Jet, V s = poly q) ∧
      (∀ s, pr (G s 0) = 0) := by
  obtain ⟨R,T,hR,hT,he,h0,hdeg⟩ := trials x n
  let a := radius*((n:ℝ)+1)
  have ha : a ≠ 0 := mul_ne_zero radius_pos.ne' (by positivity)
  let u (s : Rate) := a⁻¹ • pr (R s 0)
  have cu : Continuous u := (continuous_const (y := a⁻¹)).smul
    (pr.continuous.comp (hR.at_t 0))
  have hg := (hR.add (inner_C.apply_const cu)).add
    (inner_f.smul_const ((continuous_const (y := a)).smul cu).neg)
  refine ⟨_, _, hg, hT.add (PF.power (n+1) cu), ?_, ?_,
    fun s => final_degree (hdeg s) _, ?_⟩
  · intro s
    exact final_equation (he s) (u s) (by unfold u; rw [map_smul, pr_ker, smul_zero])
  · intro s; simp [h0]
  · intro s
    change pr (R s 0 + (innerSystem s).C 0 (u s) +
      (innerSystem s).f 0 • (-(a • u s))) = 0
    unfold u
    rw [(innerSystem s).hf0, one_smul, smul_inv_smul₀ ha, map_add, map_add,
      map_smul, map_smul, (innerSystem s).project, smul_zero, add_zero, map_neg, pr_sq,
      add_neg_cancel]

theorem trial_identity {s : Rate} {l : ℕ} {T : ℝ → Jet} {A : Fin l → Jet}
    (he : (innerSystem s).Equation 130 (-T) (poly A)) :
    Residual (generator .inner s) (speed .inner) (index .inner)
      (fun t => Arb.f .inner s t.val) (Arb.C .inner s) A T := by
  intro t ht
  have h := ((innerSystem s).eq_iff.mp he t.val ⟨t.property.1,ht⟩).deriv
  rw [deriv.neg, Pi.neg_apply, map_neg, neg_neg, forcingTerm, Pi.neg_apply, map_neg, smul_neg] at h
  have hp := (mul_pos radius_pos (pow_pos t.property.1 2)).ne'
  have hx := congrArg (fun z : Jet => (radius*t.val^2) • z) h
  rw [smul_smul,mul_one_div_cancel hp,one_smul,smul_neg] at hx
  change -(scaledK (innerSystem s).k (T t.val)) +
    t.val • (((innerSystem s).f t.val)⁻¹ • (innerSystem s).C t.val) (T t.val) -
    (radius*t.val^2) • deriv T t.val =
    t.val^(130+1) • (((innerSystem s).f t.val)⁻¹ • poly A t.val)
  rw [sub_eq_add_neg, hx]
  module

theorem inner_degree (x : Jet) :
    ∃ p : Arb.PolynomialInput .inner, PF p.T ∧ (∀ s, p.T s 0 = pr x) ∧
      (∀ s, ∃ q : Fin 131 → Jet, p.T s = poly q) ∧
      (∀ s, pr (poly (p.R s) 0) = 0) := by
  obtain ⟨G,V,hG,hV,he,h0,hd,hp⟩ := finished_trials x 129
  obtain ⟨l,A,hc,ha⟩ := Arb.pf_array hG
  refine ⟨⟨l,A,V,fun s => (hV.at_rate s).smooth.differentiable (by simp),
    fun s => trial_identity (by rw [← ha s]; exact he s),hV.at_t 1,hc⟩,hV,h0,hd,?_⟩
  · intro s
    change pr (poly (A s) 0) = 0
    rw [← ha s,hp]

#print axioms finished_trials
#print axioms trial_identity
#print axioms inner_degree
end PC3461.Evans.Horizon
