import EvansPolyOps
import EvansSmooth
import EvansArbArrays
import EvansArbMoment
import EvansArbAssembly

/-! Construct an ingoing trial to arbitrary order, simultaneously on the
whole closed rate interval, from the explicit sparse coefficients. -/
noncomputable section
open Set
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace PC3461.Evans.Horizon
open Irregular

def innerSystem (s : Rate) : Irregular where
  k := k s
  hk := k_pos s
  f := Arb.f .inner s
  hf := finite_poly _
  hf0 := Arb.f_zero .inner s
  hf1 := fun _ ht => Arb.f_bound .inner s ht.1.le
  C := poly (Arb.C .inner s)
  hC := finite_poly _
  hC0 := (Arb.poly_zero _).trans (Arb.C_zero s)
  hnorm := fun t ht => (divided_bound (f := fun x => Arb.f .inner s x.val)
    (fun x => Arb.f_bound .inner s x.property.1.le) (Arb.C .inner s)
    ⟨t,ht.1,ht.2.le⟩).trans (Arb.mass_bound _ _)

theorem inner_f : PF (fun s => (innerSystem s).f) :=
  PF.poly (v := Arb.den .inner) (Arb.den_cont _)

theorem inner_C : PF (fun s => (innerSystem s).C) :=
  PF.poly (v := Arb.C .inner) (Arb.C_cont _)

private theorem continuous_invK {v : Rate → Jet} (hv : Continuous v) :
    Continuous (fun s => invK (innerSystem s).k (v s)) := by
  have hk : Continuous (fun s : Rate => k s) := by unfold k w; fun_prop
  have h := (hk.inv₀ fun s => (k_pos s).ne').smul
    ((cl U).continuous.comp ((scale weights).continuous.comp hv))
  exact (scale (fun i => (weights i)⁻¹)).continuous.comp h

/-- The value at order zero is free. At positive orders solvability
determines it from the previous residual. -/
private theorem choose_pair {d : ℕ} {R : Rate → ℝ → Jet} (x : Jet)
    (hR : PF R) (h0 : d = 0 → ∀ s, R s 0 = 0) :
    ∃ u w : Rate → Jet, Continuous u ∧ Continuous w ∧
      (d = 0 → ∀ s, u s = pr x) ∧
      (∀ s, scaledK (innerSystem s).k (u s) = 0) ∧
      ∀ s, (innerSystem s).C 0 (u s) + R s 0 =
        scaledK (innerSystem s).k (w s) + (radius*d) • (u s) := by
  let z (s : Rate) := if d = 0 then x else (radius * (d:ℝ))⁻¹ • R s 0
  have cz : Continuous z := by
    unfold z
    split_ifs
    · exact continuous_const
    · exact (continuous_const (y := (radius * (d:ℝ))⁻¹)).smul (hR.at_t 0)
  let u (s : Rate) := pr (z s)
  let y (s : Rate) := (innerSystem s).C 0 (u s) + R s 0
  have cu : Continuous u := pr.continuous.comp cz
  have cy : Continuous y := ((inner_C.at_t 0).clm_apply cu).add (hR.at_t 0)
  refine ⟨u,_,cu,continuous_invK cy,?_,fun s => pr_ker _ (z s),?_⟩
  · intro hd s
    simp [u,z,hd]
  · intro s
    have hy : pr (y s) = (radius*d) • u s := by
      unfold y u
      rw [map_add, (innerSystem s).project, zero_add]
      by_cases h : d = 0
      · rw [h0 h s, map_zero,h,Nat.cast_zero,mul_zero, zero_smul]
      · have hd := mul_ne_zero radius_pos.ne' (Nat.cast_ne_zero (R := ℝ) |>.mpr h)
        simp only [z, ite_eq_right h, map_smul,smul_inv_smul₀ hd]
    rw [(innerSystem s).inverse, hy, sub_add_cancel]

private theorem adjust_degree {d : ℕ} {T : ℝ → Jet}
    (h : ∃ q : Fin (d+1) → Jet, T = poly q) (u w : Jet) :
    ∃ q : Fin (d+2) → Jet, (fun t => T t + (t^d • u + t^(d+1) • w)) = poly q := by
  obtain ⟨q,rfl⟩ := h
  let q' : Fin (d+1) → Jet := fun i => q i + if i = Fin.last d then u else 0
  refine ⟨Fin.snoc (α := fun _ => Jet) q' w, ?_⟩
  funext t
  unfold poly
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, q',
    smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, add_assoc]

theorem correct_family {d : ℕ} {R T : Rate → ℝ → Jet} (x : Jet)
    (hR : PF R) (hT : PF T) (h0 : d = 0 → ∀ s, R s 0 = 0)
    (hE : ∀ s, (innerSystem s).Equation d (-(T s)) (R s)) :
    ∃ G V : Rate → ℝ → Jet, PF G ∧ PF V ∧
    (∀ s, (innerSystem s).Equation (d+1) (-(V s)) (G s)) ∧
    (∀ s, V s 0 = T s 0 + if d = 0 then pr x else 0) ∧
    (∀ s, (∃ q : Fin (d+1) → Jet, T s = poly q) →
       ∃ q : Fin (d+2) → Jet, V s = poly q) := by
  obtain ⟨u,w,cu,cw,u0,hu,he⟩ := choose_pair x hR h0
  have hc := ((inner_C.at_t 0).clm_apply cu).add (hR.at_t 0)
  have hw : Continuous (fun s => (radius*((d:ℝ)+1)) • w s) := (continuous_const (y := (radius*((d:ℝ)+1)))).smul cw
  have hp := (((inner_C.apply_const cu).add hR).add
    (inner_f.smul_const hc.neg)).add
    (((inner_C.apply_const cw).add (inner_f.smul_const hw.neg)).shift)
  obtain ⟨G,hG,eq⟩ := hp.tail
  refine ⟨G,_,hG,hT.add ((PF.power d cu).add (PF.power (d+1) cw)),?_,?_,
    fun s h => adjust_degree h (u s) (w s)⟩
  · intro s
    have h (t : ℝ) := (eq s t).symm
    have h' := (innerSystem s).correct (G := G s) (w := w s) (hE s) (hu s) (by
      intro t
      rw [← he s]
      simpa only [(innerSystem s).hf0,one_smul,zero_smul,add_neg_cancel,zero_add, Pi.neg_apply, Pi.add_apply] using h t)
    rw [show -(T s) - adjust d (u s) (w s) = -(T s + adjust d (u s) (w s)) by abel] at h'
    exact h'
  · intro s
    by_cases h : d = 0
    · simp [h, u0 h s]
    · simp [h,zero_pow h]

/-- A trial for the actual normalized equation at every positive order. -/
theorem trials (x : Jet) (d : ℕ) :
    ∃ R T : Rate → ℝ → Jet, PF R ∧ PF T ∧
    (∀ s, (innerSystem s).Equation (d+1) (-(T s)) (R s)) ∧
    (∀ s, T s 0 = pr x) ∧
    (∀ s, ∃ q : Fin (d+2) → Jet, T s = poly q) := by
  induction d with
  | zero =>
    have hz := PF.const (fun _ => (0:Jet)) continuous_const
    obtain ⟨R,T,hR,hT,hE,h,deg⟩ := correct_family (d := 0) x hz hz (by simp) (by
      intro s t ht
      simp)
    exact ⟨R,T,hR,hT,hE,fun s => by simpa using h s,
      fun s => deg s ⟨fun _ => 0, by funext; simp [poly]⟩⟩
  | succ d ih =>
    obtain ⟨R,T,hR,hT,hE,h,deg⟩ := ih
    obtain ⟨G,V,hG,hV,hE',h',deg'⟩ := correct_family x hR hT (by simp) hE
    exact ⟨G,V,hG,hV,hE',fun s => by simpa only [Nat.succ_ne_zero,ite_false,add_zero,h] using h' s,
      fun s => deg' s (deg s)⟩

#print axioms innerSystem
#print axioms correct_family
#print axioms trials
end PC3461.Evans.Horizon
