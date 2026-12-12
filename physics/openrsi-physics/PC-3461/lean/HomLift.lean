import ConeResult

/- A continuous representative of a global unitary action in the
ordinary regular charts differs from that action by a fixed target
deck transformation on a neighbourhood of the chosen point. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Cone
open Global Hopf LensTorus AdSGeometry

theorem deck_unitary (θ : Torus) : Unitary (deckLinear θ) 1 := by
  have val (u : C) : deckLinear θ u =
      ((θ.1.toCircle:ℂ)*u.1,conj (θ.2.toCircle:ℂ)*u.2) := rfl
  refine ⟨by norm_num,?_,?_⟩
  · intro u
    simp [val,normSq]
  intro u v
  have e (p : Circle) (x y : ℂ) : conj ((p:ℂ)*x)*((p:ℂ)*y) = conj x*y := by
    rw [map_mul,mul_mul_mul_comm,Complex.conj_mul']
    simp
  rw [one_mul,contact,contact,herm,herm,val,val]
  simp only [← Circle.coe_inv_eq_conj,e]

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space} {x : E}
  {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {c d : ℝ} {U : Endo} {f : E → E}
  {φ : Spacetime q ≃ₜ Spacetime w}

theorem representative (h : Unitary U 1)
    (form : ∀ (V R : ℝ) (z : S3), φ (V,R,orbit q z) = (c*V+d,R/c,descend w U h z))
    (hx : x ∈ band) (cf : ContinuousAt f x) (hf : f x ∈ band)
    (rep : ∀ᶠ y in 𝓝 x, projection b w (f y) = φ (projection a q y)) :
    ∃ N, Unitary N 1 ∧ ∀ᶠ y in 𝓝 x, v (f y) = c*v y+d ∧
      AdSGeometry.r (f y) = AdSGeometry.r y/c ∧ z b (f y) = N (z a y) := by
  let A := action U h ∘ ang a
  let B := ang b ∘ f
  have step : ∀ᶠ y in 𝓝 x, v (f y) = c*v y+d ∧ AdSGeometry.r (f y) = AdSGeometry.r y/c ∧
      orbit w (A y) = orbit w (B y) := by
    filter_upwards [rep] with y hy
    rw [projection,projection,form] at hy
    exact ⟨(Prod.mk.inj hy).1,(Prod.mk.inj (Prod.mk.inj hy).2).1,
      (Prod.mk.inj (Prod.mk.inj hy).2).2.symm⟩
  obtain ⟨θ,hθ,e⟩ := (orbit_eq w _ _).mp step.self_of_nhds.2.2
  have ca : ContinuousAt (fun y => rotateS θ (A y)) x :=
    (continuous_const_vadd θ).continuousAt.comp
      ((action_cont U h).continuousAt.comp (ang_cont a hx))
  have cb : ContinuousAt B x := (ang_cont b hf).comp cf
  obtain ⟨chart,hit,eq⟩ := (covering w).isLocalHomeomorph (B x)
  have ui : Unitary ((deckLinear θ).comp U) 1 := by
    simpa only [one_mul] using (deck_unitary θ).compose h
  refine ⟨_,ui,?_⟩
  filter_upwards [step,cb.eventually (chart.open_source.eventually_mem hit),
    ca.eventually (chart.open_source.eventually_mem (e.symm ▸ hit : rotateS θ (A x) ∈ chart.source))]
    with y hy by' ay
  have eo := (orbit_eq w (A y) _).mpr ⟨θ,hθ,rfl⟩
  have eb : B y = rotateS θ (A y) := chart.injOn by' ay (by rw [← eq]; exact hy.2.2.symm.trans eo)
  have ez := congrArg (fun z : S3 => change z) eb
  simp only [A,B,Function.comp_apply,deck_linear,action_change] at ez
  exact ⟨hy.1,hy.2.1,ez⟩

#print axioms deck_unitary
#print axioms representative
end PC3461.Cone
end
