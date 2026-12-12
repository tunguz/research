import ActionTorsion
import ActionData

/- Continuous real one-parameter subgroups of the circle have a
linear lift. A nontrivial one-parameter subgroup of the torus with
the same kernel therefore sweeps a primitive integer circle. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus Orbit

def flow (v : Plane) (t : ℝ) := LensLattice.reduce (t • v)
def direction (P : Rod) : Plane := (P.1,P.2)
@[simp] theorem flow_zero (v : Plane) : flow v 0 = 0 := by simp [flow]
theorem flow_add (v : Plane) (t u : ℝ) : flow v (t+u) = flow v t + flow v u := by
  simp [flow,add_smul]
theorem reduce_cont : Continuous LensLattice.reduce :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)
theorem flow_cont (v : Plane) : Continuous (flow v) :=
  reduce_cont.comp (continuous_id.smul continuous_const)

theorem flow_rod (P : Rod) (x : ℝ) : flow (direction P) x = circle P (↑x) := by
  apply Prod.ext
  · change ↑(x*P.1) = P.1 • (↑x : UnitAddCircle)
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_comm]
  change ↑(x*P.2) = P.2 • (↑x : UnitAddCircle)
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_comm]

theorem line_lift {F : ℝ → UnitAddCircle} (cf : Continuous F)
    (add : ∀ t u, F (t+u) = F t+F u) : ∃ c : ℝ, ∀ t, F t = ↑(t*c) := by
  let pi := ((↑) : ℝ → UnitAddCircle)
  have cov : IsCoveringMap pi := AddCircle.isCoveringMap_coe 1
  have z : pi 0 = F 0 := by symm; simpa [pi] using (add 0 0)
  obtain ⟨G,⟨g0,eq⟩,_⟩ := cov.existsUnique_continuousMap_lifts (⟨F,cf⟩ : C(ℝ,UnitAddCircle)) 0 0 z
  have e (t : ℝ) : pi (G t) = F t := congrFun eq t
  have a (u v : ℝ) : G (u+v) = G u+G v := by
    have em : pi ∘ (fun t => G (u+t)) = pi ∘ (fun t => G u + G t) := by
      funext t
      change pi (G (u+t)) = pi (G u)+pi (G t)
      rw [e,e,e,add]
    have k := cov.eq_of_comp_eq (show Continuous (fun t => G (u+t)) by fun_prop)
      (show Continuous (fun t => G u+G t) by fun_prop) em 0 (by simp [g0])
    exact congrFun k v
  let g : ℝ →+ ℝ := ⟨⟨G,g0⟩,a⟩
  have m (t : ℝ) : G t = t*G 1 := by
    have u := map_real_smul g G.continuous t 1
    simpa [g] using u
  exact ⟨G 1,fun t => (e t).symm.trans (congrArg pi (m t))⟩

theorem nontrivial {v : Plane} (hv : v ≠ 0) : ∃ t, flow v t ≠ 0 := by
  have h : ((↑((1:ℝ)/2)):UnitAddCircle) ≠ 0 := by
    rw [ne_eq,AddCircle.coe_eq_zero_iff]
    rintro ⟨n,hn⟩
    rw [zsmul_eq_mul,mul_one] at hn
    have l : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have r : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    omega
  by_cases e : v.1 = 0
  · have k : v.2 ≠ 0 := fun he => hv (Prod.ext e he)
    refine ⟨1/2/v.2,fun hn => h ?_⟩
    have a : ((↑(1/2/v.2*v.2)):UnitAddCircle)=0 := congrArg Prod.snd hn
    rwa [div_mul_cancel₀ _ k] at a
  refine ⟨1/2/v.1,fun hn => h ?_⟩
  have a : ((↑(1/2/v.1*v.1)):UnitAddCircle)=0 := congrArg Prod.fst hn
  rwa [div_mul_cancel₀ _ e] at a

theorem rod_coprime {P : Rod} (inj : ∀ u, circle P u = 0 → u = 0) :
    IsCoprime P.1 P.2 := by
  have unit (d : ℤ) (hd : d ≠ 0) (h₁ : d ∣ P.1) (h₂ : d ∣ P.2) : IsUnit d := by
    have nd : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    have f (a : ℤ) (ha : d ∣ a) : a • (↑((d:ℝ)⁻¹) : UnitAddCircle) = 0 := by
      rw [← AddCircle.coe_zsmul,zsmul_eq_mul,AddCircle.coe_eq_zero_iff]
      obtain ⟨j,hj⟩ := ha
      refine ⟨j,?_⟩
      rw [hj,zsmul_eq_mul,mul_one,Int.cast_mul]
      field_simp
    have z := inj _ (Prod.ext (f _ h₁) (f _ h₂))
    obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp z
    rw [zsmul_eq_mul,mul_one] at hj
    apply isUnit_of_dvd_one
    refine ⟨j,?_⟩
    have e : (1:ℝ) = d*(j:ℝ) := by rw [hj,mul_inv_cancel₀ nd]
    exact_mod_cast e
  apply EuclideanDomain.isCoprime_of_dvd
  · rintro ⟨a,b⟩
    have e := unit 2 (by norm_num) (by rw [a]; simp) (by rw [b]; simp)
    norm_num [Int.isUnit_iff] at e
  intro d hd e a b
  exact hd (unit d e a b)

theorem rod_of_flow {v : Plane} (hv : v ≠ 0) {F : ℝ → UnitAddCircle}
    (cf : Continuous F) (add : ∀ t u, F (t+u) = F t+F u)
    (ker : ∀ t, F t=0 ↔ flow v t=0) :
    ∃ P : Rod, IsCoprime P.1 P.2 ∧ ∃ c : ℝ, c ≠ 0 ∧
      v = c • direction P ∧ ∀ t, F t = ↑(t*c) ∧ flow v t = circle P (F t) := by
  obtain ⟨c,r⟩ := line_lift cf add
  have hc : c ≠ 0 := by
    intro e
    obtain ⟨t,h⟩ := nontrivial hv
    apply h
    rw [← ker,r,e,mul_zero]
    rfl
  have eq : flow v c⁻¹ = 0 := by
    rw [← ker,r,inv_mul_cancel₀ hc,AddCircle.coe_eq_zero_iff]
    exact ⟨1,one_smul _ _⟩
  obtain ⟨⟨i,e⟩,j,d⟩ := (LensLattice.periods_iff _ _).mp
    (show ((c⁻¹*v.1,c⁻¹*v.2) : Plane) ∈ LensLattice.periods from eq)
  let P : Rod := (i,j)
  have ev : v = c • direction P := by
    apply Prod.ext
    · change v.1 = c*(i:ℝ)
      rw [e,mul_inv_cancel_left₀ hc]
    change v.2 = c*(j:ℝ)
    rw [d,mul_inv_cancel_left₀ hc]
  have eq' (t : ℝ) : flow v t = circle P (F t) := by
    rw [r,← flow_rod,ev]
    simp [flow,smul_smul]
  refine ⟨P,rod_coprime ?_,c,hc,ev,fun t => ⟨r t,eq' t⟩⟩
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  have ex := r (x/c)
  rw [div_mul_cancel₀ _ hc] at ex
  change circle P (↑x) = 0 → (↑x:UnitAddCircle) = 0
  rw [← ex,← eq',ker]
  exact id

#print axioms line_lift
#print axioms rod_coprime
#print axioms rod_of_flow
end PC3461.Action
end
