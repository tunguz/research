import LineHausdorff

/- Every doubled primitive character is nontrivial on some point stabilizer. This excludes finite reflection endpoints without assuming orientability. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {q : H → X} (h : Action.Quotient q)

omit [AddAction Torus H] in
theorem no_winding [CompactSpace H] (l : Lifts H)
    {F : H → UnitAddCircle} {s : UnitAddCircle → H}
    (cf : Continuous F) (cs : Continuous s) (eq : ∀ y, F (s y) = (2:ℤ) • y) : False := by
  let exp := ((↑) : ℝ → UnitAddCircle)
  have cover : IsCoveringMap exp := AddCircle.isCoveringMap_coe 1
  obtain ⟨G,cg,g₀,e⟩ := l F cf (s (exp 0)) 0 (by rw [eq]; simp [exp])
  let f (x : ℝ) := (2:ℤ) • x
  have main : exp ∘ (G ∘ s ∘ exp) = exp ∘ f := by
    funext x
    exact (e _).trans ((eq _).trans (AddCircle.coe_zsmul 1).symm)
  have he := cover.eq_of_comp_eq (cg.comp (cs.comp cover.continuous))
    (show Continuous f by unfold f; fun_prop) main 0 (by simp [f,g₀])
  obtain ⟨B,hB⟩ := (isCompact_range cg).bddAbove
  have upper := hB (show f (B/2+1) ∈ range G from ⟨_,congrFun he _⟩)
  simp [f] at upper
  linarith

variable [T2Space H] [ContinuousVAdd Torus H]

theorem globally_nontrivial [CompactSpace H] (l : Lifts H)
    (d : Interval H) {P : Rod} (ip : IsCoprime P.1 P.2)
    (kill : ∀ y : H, ∀ t : Torus, t +ᵥ y = y → (2:ℤ) • character P t = 0) :
    False := by
  obtain ⟨f,cf,ef⟩ := d.transversal
  let o (v : Cylinder) := v.2 +ᵥ f v.1
  have co : Continuous o := continuous_snd.vadd (cf.comp continuous_fst)
  have so : Function.Surjective o := by
    intro y
    obtain ⟨t,ht⟩ := (d.fibers _ y).mp (ef (d.σ y))
    exact ⟨(d.σ y,t),ht⟩
  have quo := Topology.IsQuotientMap.of_surjective_continuous so co
  choose p hp using so
  let F (y : H) := (2:ℤ) • character P (p y).2
  have onOrbit (z : Cylinder) : F (o z) = (2:ℤ) • character P z.2 := by
    let u := p (o z)
    have e : u.2 +ᵥ f u.1 = z.2 +ᵥ f z.1 := hp _
    have r : (u.2-z.2) +ᵥ f u.1 = f z.1 := by
      rw [sub_eq_neg_add,add_vadd,neg_vadd_eq_iff]
      exact e
    have a : u.1 = z.1 := by
      simpa only [ef _] using (d.fibers _ _).mpr ⟨_,r⟩
    rw [← a] at r
    have k := kill _ _ r
    rw [map_sub,smul_sub,sub_eq_zero] at k
    exact k
  have hF : Continuous F := quo.continuous_iff.mpr
    ((((character_cont P).comp continuous_snd).const_smul (2:ℤ)).congr
      (fun z => (onOrbit z).symm))
  obtain ⟨a,b,e⟩ := ip
  let Q' : Rod := (-b,a)
  have de : det P Q' = 1 := by unfold det Q'; dsimp; linear_combination e
  let z : Segment := ⟨0,by constructor <;> norm_num⟩
  let s := fun y => o (z,circle Q' y)
  have cs : Continuous s := co.comp (continuous_const.prodMk (by unfold circle; fun_prop))
  apply no_winding l hF cs
  intro y
  unfold s
  rw [onOrbit]
  change (2:ℤ) • character P (circle Q' y) = _
  rw [character_circle,de,one_smul]

#print axioms no_winding
#print axioms globally_nontrivial
end PC3461.Line
end
