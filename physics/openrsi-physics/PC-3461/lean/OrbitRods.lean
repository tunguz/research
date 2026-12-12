import GlobalResult

/- Relate the two primitive circle stabilizers in an arbitrary
effective torus basis to the torus of ordered rod angles. Their
integer determinant fixes the order of the kernel. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Orbit
open LensTorus

abbrev Rod := ℤ × ℤ
def det (P Q : Rod) : ℤ := P.1*Q.2-P.2*Q.1
def circle (P : Rod) (s : UnitAddCircle) : Torus := (P.1 • s,P.2 • s)
def turns (P Q : Rod) : Torus →+ Torus where
  toFun t := circle P t.1 + circle Q t.2
  map_zero' := by simp [circle]
  map_add' := by intros; simp [circle,smul_add]; constructor <;> abel

theorem turns_cont (P Q : Rod) : Continuous (turns P Q) := by
  change Continuous (fun t : Torus => circle P t.1 + circle Q t.2)
  unfold circle
  fun_prop

variable {P Q : Rod} {s t : UnitAddCircle}

theorem primitive (hp : IsCoprime P.1 P.2) : Function.Injective (circle P) := by
  obtain ⟨a,b,e⟩ := hp
  intro s t h
  have law (x : UnitAddCircle) : a • (circle P x).1 + b • (circle P x).2 = x := by
    change a • P.1 • x + b • P.2 • x = _
    rw [← mul_smul,← mul_smul,← add_smul,e,one_smul]
  exact (law s).symm.trans ((congrArg (fun z : Torus => a • z.1 + b • z.2) h).trans (law t))

theorem free (hp : IsCoprime P.1 P.2) (hq : IsCoprime Q.1 Q.2) :
    Free (turns P Q).ker := by
  rw [free_iff]
  constructor
  · intro s t e
    have h : circle P s.val.1 + circle Q s.val.2 = circle P t.val.1 + circle Q t.val.2 :=
      s.property.trans t.property.symm
    change s.val.1 = t.val.1 at e
    rw [e] at h
    exact Subtype.ext (Prod.ext e (primitive hq (add_left_cancel h)))
  intro s t e
  have h : circle P s.val.1 + circle Q s.val.2 = circle P t.val.1 + circle Q t.val.2 :=
    s.property.trans t.property.symm
  change s.val.2 = t.val.2 at e
  rw [e] at h
  exact Subtype.ext (Prod.ext (primitive hp (add_right_cancel h)) e)

private theorem divide {n : ℤ} (hn : n ≠ 0) (u : UnitAddCircle) :
    ∃ v : UnitAddCircle, n • v = u := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨↑(x/n : ℝ),?_⟩
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hn)]

theorem onto (hd : det P Q ≠ 0) : Function.Surjective (turns P Q) := by
  intro t
  obtain ⟨x,hx⟩ := divide hd t.1
  obtain ⟨y,hy⟩ := divide hd t.2
  refine ⟨(Q.2 • x-Q.1 • y,P.1 • y-P.2 • x),?_⟩
  apply Prod.ext
  · rw [← hx]
    change P.1 • _ + Q.1 • _ = _
    dsimp [det]
    module
  rw [← hy]
  change P.2 • _ + Q.2 • _ = _
  dsimp [det]
  module

theorem torsion_iff (hp : IsCoprime P.1 P.2) (t : UnitAddCircle) :
    (∃ s, (s,t) ∈ (turns P Q).ker) ↔ (det P Q).natAbs • t = 0 := by
  rw [natAbs_nsmul_eq_zero]
  constructor
  · rintro ⟨s,h⟩
    have l : P.1 • s + Q.1 • t = 0 := congrArg Prod.fst (show turns P Q (s,t) = 0 from h)
    have r : P.2 • s + Q.2 • t = 0 := congrArg Prod.snd (show turns P Q (s,t) = 0 from h)
    unfold det
    calc
      _ = P.1 • (P.2 • s + Q.2 • t) - P.2 • (P.1 • s + Q.1 • t) := by module
      _ = _ := by rw [r,l]; simp
  intro h
  obtain ⟨a,b,e⟩ := hp
  let s := -(a*Q.1+b*Q.2) • t
  have zero : (a*P.1+b*P.2) • t = t := by rw [e,one_smul]
  change ∃ s, turns P Q (s,t) = 0
  refine ⟨s,Prod.ext ?_ ?_⟩
  · change P.1 • s + Q.1 • t = 0
    calc
      _ = -b • det P Q • t + Q.1 • (t-(a*P.1+b*P.2) • t) := by unfold s det; module
      _ = _ := by rw [zero,h]; simp
  change P.2 • s + Q.2 • t = 0
  calc
    _ = a • det P Q • t + Q.2 • (t-(a*P.1+b*P.2) • t) := by unfold s det; module
    _ = _ := by rw [zero,h]; simp

#print axioms free
#print axioms onto
#print axioms torsion_iff
end PC3461.Orbit
end
