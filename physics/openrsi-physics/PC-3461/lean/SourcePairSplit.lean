import SourcePairResult

/- On the completed quotient, every isometry separates the two base
coordinates from the horizon. The warp factor is preserved in both
the varying and the homogeneous cases. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Original
open Global
variable {M N : Space} {m n : ℕ} [NeZero m] [NeZero n]
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {Φ Ψ : Spacetime q ≃ₜ Spacetime w}
    {c d : ℝ}
    (fa : Full M) (fb : Full N) (ha : Twisted M) (hb : Twisted N)

include fa fb ha hb

theorem separated (h : Atlas.Preserves M N q w Φ) :
    ∃ c d : ℝ, c≠0 ∧ ∀ (V R : ℝ) (z : Horizon q),
      Φ (V,R,z)=(c*V+d,R/c,(Φ (0,0,z)).2.2) ∧
      N.G (radialCoord w (Φ (0,0,z)).2.2)=M.G (radialCoord q z) := by
  by_cases vary : Varying M
  · obtain ⟨_,_,c,d,u,θ,nc,sg,g,_,e⟩ := (Atlas.varying_maps fa fb ha hb vary).mp h
    refine ⟨c,d,nc,fun V R z => ?_⟩
    obtain ⟨y,rfl⟩ := orbit_surj _ z
    rw [e,e]
    refine ⟨rfl,?_⟩
    change N.G (coord (rotateS θ (exchange (swap u) y)))=M.G (coord y)
    obtain ⟨s,l⟩ := point_surj y
    have k := exchange_point sg (coord_mem y) s
    rw [l] at k
    rw [coord_rotate,k,coord_point]
    · exact (g _ (coord_mem y)).1
    rcases sq_eq_one_iff.mp sg with i|i <;> rw [i] <;>
      constructor <;> linarith [(coord_mem y).1,(coord_mem y).2]
  obtain ⟨μ,a,b⟩ := Cone.constant_pair ha hb vary ((Atlas.overlap_iff fa fb ha hb).mp h)
  obtain ⟨c,d,U,unit,nc,e⟩ := (Atlas.homogeneous_maps fa fb ha hb a b).mp h
  refine ⟨c,d,nc,fun V R z => ?_⟩
  obtain ⟨y,rfl⟩ := orbit_surj _ z
  rw [e,e]
  refine ⟨rfl,?_⟩
  change N.G (coord (Cone.action U unit y))=M.G (coord y)
  exact (b.2 _ (coord_mem _)).1.trans (a.2 _ (coord_mem _)).1.symm

theorem change_base (h : Atlas.Preserves M N q w Φ) (nc : c ≠ 0)
    (e : ∀ (V R : ℝ) (z : Horizon q), Ψ (V,R,z)=(c*V+d,R/c,(Φ (V,R,z)).2.2)) :
    Atlas.Preserves M N q w Ψ := by
  by_cases vary : Varying M
  · obtain ⟨o,k,_,_,u,θ,_,sg,g,l,y⟩ := (Atlas.varying_maps fa fb ha hb vary).mp h
    apply (Atlas.varying_maps fa fb ha hb vary).mpr
    exact ⟨o,k,c,d,u,θ,nc,sg,g,l,fun V R z => by rw [e,y]⟩
  obtain ⟨μ,a,b⟩ := Cone.constant_pair ha hb vary ((Atlas.overlap_iff fa fb ha hb).mp h)
  obtain ⟨_,_,U,unit,_,y⟩ := (Atlas.homogeneous_maps fa fb ha hb a b).mp h
  exact (Atlas.homogeneous_maps fa fb ha hb a b).mpr
    ⟨c,d,U,unit,nc,fun V R z => by rw [e,y]⟩

theorem separate_pair (h : Atlas.Preserves M N q w Φ) :
    ∃ (c d : ℝ) (ψ : Horizon q ≃ₜ Horizon w), c ≠ 0 ∧
      Pair.Preserves M N q w ψ ∧
      (∀ z, N.G (radialCoord w (ψ z))=M.G (radialCoord q z)) ∧
      ∀ (V R : ℝ) (z : Horizon q), Φ (V,R,z)=(c*V+d,R/c,ψ z) := by
  obtain ⟨c,d,nc,e⟩ := separated fa fb ha hb h
  let ψ : Horizon q ≃ₜ Horizon w := {
    toFun z := (Φ (0,0,z)).2.2
    invFun z := (Φ.symm (d,0,z)).2.2
    left_inv z := by
      have l : Φ (0,0,z)=(d,0,(Φ (0,0,z)).2.2) := by simpa using (e 0 0 z).1
      dsimp only
      rw [←l,Φ.symm_apply_apply]
    right_inv z := by
      obtain ⟨⟨V,R,y⟩,r⟩ := Φ.surjective (d,0,z)
      dsimp only
      rw [←r,Φ.symm_apply_apply]
      exact congrArg (fun x : Spacetime w => x.2.2) ((e V R y).1.symm.trans r)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine ⟨c,d,ψ,nc,?_,fun z => (e 0 0 z).2,fun V R z => (e V R z).1⟩
  apply (Pair.product_iff fa fb ha hb).mpr
  apply change_base fa fb ha hb h (d:=0) one_ne_zero
  intro V R z
  rw [(e V R z).1,one_mul,add_zero,div_one]
  rfl

#print axioms separated
#print axioms change_base
#print axioms separate_pair
end PC3461.Original
end
