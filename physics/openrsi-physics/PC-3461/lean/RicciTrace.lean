import RicciCore

/- Independence of the dual frames and invariance of the Einstein equation. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

variable {a b : Chart} {x y : E} {p q d f : Fin 5 → E}

theorem Nonsingular.ext (h : Nonsingular a x) {u w : E}
    (e : ∀ z, a.g x u z = a.g x w z) : u = w := by
  have eq : coeff a x u = coeff a x w := ContinuousLinearMap.ext e
  obtain ⟨M,j⟩ := h
  rw [← j] at eq
  exact M.injective eq

theorem Dual.other (h : Dual (a.g x) p q) (n : Nonsingular a x) (z : E) :
    ∑ i, a.g x z (p i) • q i = z := by
  apply n.ext
  intro t
  have ht := congrArg (a.g x z) (h t)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at ht ⊢
  simpa only [mul_comm] using ht

theorem change_frame (n : Nonsingular a x)
    (h : Dual (a.g x) p q) (e : Dual (a.g x) d f) (u w : E) :
    contraction a x p q u w = contraction a x d f u w := by
  calc
    _ = ∑ i, ∑ j, a.g x (f j) (p i) * R a x (d j) u (q i) w := by
      apply Finset.sum_congr rfl
      intro i _
      have eq := congrArg (fun z => R a x z u (q i) w) (e (p i))
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at eq
      exact eq.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have eq := congrArg (fun z => R a x (d j) u z w) (h.other n (f j))
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at eq
      exact eq

theorem of_frame (n : Nonsingular a x) (h : Dual (a.g x) p q)
    (e : ∀ u w, contraction a x p q u w = -a.g x u w) : Einstein a x :=
  ⟨⟨p,q,h⟩,fun _ _ l u w => (change_frame n l h _ _).trans (e u w)⟩

theorem pull {L : E →L[ℝ] E} (bij : Function.Bijective L)
    (met : ∀ i j, a.g x i j = b.g y (L i) (L j))
    (curv : ∀ i j k m, R a x i j k m = R b y (L i) (L j) (L k) (L m))
    (nb : Nonsingular a x) (iso : Einstein b y) : Einstein a x := by
  let T := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2)
  obtain ⟨p,q,d⟩ := iso.1
  have inv (u : E) : L (T.symm u) = u := T.apply_symm_apply u
  apply of_frame nb (p:=T.symm ∘ p) (q:=T.symm ∘ q)
  · intro z
    apply bij.1
    simp only [map_sum,map_smul,Function.comp_apply,met,inv]
    exact d (L z)
  intro u w
  simp only [contraction,Function.comp_apply,curv,inv,met]
  exact iso.2 p q d (L u) (L w)

#print axioms change_frame
#print axioms of_frame
#print axioms pull
end PC3461.Ricci
end
