import KerrAxes

/- The normalized rods, pulled back to the original azimuths, are
precisely their unit generators up to sign and order. In particular
the cover has no extra periods. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Kerr.Horizon
open Global

variable (p : Horizon) {n : ℕ} [NeZero n]

private theorem signs {u v : Plane} (h : p.basis.symm u = v ∨ p.basis.symm u = -v) :
    ∃ j : ℝ, j^2 = 1 ∧ p.basis v = j • u := by
  rcases h with e|e
  · exact ⟨1,by norm_num,by rw [← e,LinearEquiv.apply_symm_apply,one_smul]⟩
  have m := congrArg p.basis e
  rw [LinearEquiv.apply_symm_apply,map_neg] at m
  exact ⟨-1,by norm_num,by rw [m]; simp⟩

theorem periods :
    ∃ l r : ℝ, l^2=1 ∧ r^2=1 ∧ p.basis (p.frame.rod 1) = l • e₀₁ ∧
      p.basis (p.frame.rod (-1)) = r • e₁₀ ∧
      ∀ (n : ℕ) [NeZero n] (q : (ZMod n)ˣ) (t : Plane),
        t ∈ p.frame.periods q ↔ (l*p.basis t 1,r*p.basis t 0) ∈ LensLattice.lattice q := by
  obtain ⟨l,hl,el⟩ := p.signs (p.frame.primitive (s:=1) (by norm_num)
    (p.basis.symm e₀₁) (by simpa using p.axisL))
  obtain ⟨r,hr,er⟩ := p.signs (p.frame.primitive (s:=-1) (by norm_num)
    (p.basis.symm e₁₀) (by simpa only [neg_neg,Norm.Frame.last p.frame] using p.axisR))
  refine ⟨l,r,hl,hr,el,er,fun m _ q t => ?_⟩
  let B := Lens.basis (p.frame.rod 1) (p.frame.rod (-1))
  have e (z : ℝ × ℝ) : p.basis (B z) = ![r*z.2,l*z.1] := by
    change p.basis (z.1 • p.frame.rod 1+z.2 • p.frame.rod (-1)) = _
    rw [map_add,map_smul,map_smul,el,er]
    ext i
    fin_cases i <;> simp [e₁₀,e₀₁,mul_comm]
  constructor
  · rintro ⟨z,hz,rfl⟩
    change (l*p.basis (B z) 1,r*p.basis (B z) 0) ∈ _
    rw [e]
    simpa [← mul_assoc,← sq,hl,hr] using hz
  intro h
  refine ⟨_,h,p.basis.injective ?_⟩
  rw [e]
  ext i
  fin_cases i <;> simp [← mul_assoc,← sq,hl,hr]

private theorem integral (q : (ZMod 1)ˣ) (z : ℝ × ℝ) :
    z ∈ LensLattice.lattice q ↔ z ∈ LensLattice.periods := by
  constructor
  · rintro ⟨u,_,hu⟩
    change LensLattice.reduce z = 0
    rw [← hu,show u = 0 from Subsingleton.elim _ _,map_zero]
  exact fun h => (LensLattice.admissible q).1 h

private theorem int_sign {a : ℝ} (h : a^2=1) (x : ℝ) :
    (∃ i : ℤ, (i : ℝ) = a*x) ↔ ∃ i : ℤ, (i : ℝ) = x := by
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · simp
  rw [neg_one_mul]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨-i,by rw [Int.cast_neg,hi,neg_neg]⟩
  rintro ⟨i,hi⟩
  exact ⟨-i,by rw [Int.cast_neg,hi]⟩

theorem primitive (q : (ZMod 1)ˣ) (t : Plane) :
    t ∈ p.frame.periods q ↔
    (∃ i : ℤ, (i : ℝ) = p.basis t 0) ∧ (∃ j : ℤ, (j : ℝ) = p.basis t 1) := by
  obtain ⟨l,r,hl,hr,_,_,e⟩ := p.periods
  rw [e,integral,LensLattice.periods_iff,int_sign hl,int_sign hr,and_comm]

#print axioms periods
#print axioms primitive
end PC3461.Kerr.Horizon
end
