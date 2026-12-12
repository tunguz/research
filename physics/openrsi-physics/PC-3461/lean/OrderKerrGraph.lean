import OrderCatalog

/- The local Kerr graph fills the entire zero defect sheet, with
the two axis parameters g and p both free. The alternate square
root would violate the strict right-axis inequality. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


def kerr (g p : ℝ) := 4*g*p*(1-g)*(p-g)
def project (a : Triple) : Triple := (a.1,a.2.1,kerr a.1 a.2.1)
def closing (g p : ℝ) := (1-g-Real.sqrt ((1-g)^2-4*(p-g)))/2

theorem project_analytic (a : Triple) : AnalyticAt ℝ project a := by
  unfold project kerr
  fun_prop

theorem proj_eq {u : Root} (h : ¬nonlinear u) : project u.val=u.val := by
  have e : u.val.2.2=kerr u.val.1 u.val.2.1 := not_not.mp h
  simp only [project,← e]

private theorem axis_formula {m s : ℝ} (r : Kerr.Range (-1) 1 m s) :
    Kerr.P (-1) 1 m s (-1)=m-s+(1-(m-s)-(m+s))*(m+s) := by
  have g := sub_pos.mpr (abs_lt.mp r.warp).2
  unfold Kerr.P Kerr.N Kerr.G
  rw [div_eq_iff (by linarith : m+s*(-1) ≠ 0)]
  ring

theorem kerr_values {u : Root} (h : ¬nonlinear u) :
    let g := u.val.1
    let p := u.val.2.1
    let b := closing g p
    0<g ∧ 0<b ∧ 0<1-2*g-b ∧ 0<1-g-2*b ∧ p=g+(1-g-b)*b := by
  let X := Catalog.shooting.symm u
  obtain ⟨M,_,t,e⟩ := X.gives
  have y : (Catalog.point t).onKerr := by rw [e]; exact not_not.mp h
  obtain ⟨m,s,v⟩ := (Catalog.polynomial t).mp y
  obtain ⟨r,a,_⟩ := Kerr.extract (by norm_num) M.model v
  have i : (-1:ℝ) ∈ Global.I := by norm_num
  have g : u.val.1=m-s := by
    change X.axis.1 = _
    rw [← e]
    change M.G (-1) = _
    rw [v i,Kerr.G]; ring
  have p : u.val.2.1=m-s+(1-(m-s)-(m+s))*(m+s) := by
    change X.axis.2 = _
    rw [← e]
    exact (a i).trans (axis_formula r)
  have c : closing u.val.1 u.val.2.1=m+s := by
    rw [closing,g,p,show (1-(m-s))^2-4*(m-s+(1-(m-s)-(m+s))*(m+s)-(m-s)) =
      (1-(m-s)-2*(m+s))^2 by ring, Real.sqrt_sq (by linarith [r.right])]
    ring
  dsimp only
  rw [c,g,p]
  exact ⟨by linarith [(abs_lt.mp r.warp).2],by linarith [(abs_lt.mp r.warp).1],
    by linarith [r.left],by linarith [r.right],rfl⟩

theorem kerr_data {g p b : ℝ} (a : 0<g) (d : 0<b)
    (l : 0<1-2*g-b) (r : 0<1-g-2*b) (e : p=g+(1-g-b)*b) :
    Admissible g p (kerr g p) := by
  let m := (g+b)/2
  let s := (b-g)/2
  have v : Kerr.Range (-1) 1 m s := by
    unfold m s
    refine ⟨by norm_num,abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have k : kerr g p=Kerr.K (-1) 1 m s := by
    rw [e,Kerr.K,kerr]
    unfold m s
    ring
  rw [k]
  obtain ⟨j,w⟩ := NegativeNormalization.unitSlope v.system
  refine ⟨v.pk,_,_,_,_,j,?_,?_,w⟩
  · simp only [zero_div,add_zero,Kerr.G,m,s]
    ring
  simp only [zero_div,add_zero,axis_formula v]
  rw [e]
  unfold m s
  ring

theorem kerr_open {u : Root} (h : ¬nonlinear u) :
    ∀ᶠ a in 𝓝 u.val, Admissible a.1 a.2.1 (kerr a.1 a.2.1) := by
  obtain ⟨g,b,l,r,e⟩ := kerr_values h
  have j : 0<(1-u.val.1)^2-4*(u.val.2.1-u.val.1) := by
    rw [show (1-u.val.1)^2-4*(u.val.2.1-u.val.1) =
        (1-u.val.1-2*closing u.val.1 u.val.2.1)^2 by linear_combination -4*e]
    exact pow_pos r _
  let c := fun a : Triple => closing a.1 a.2.1
  have x : Continuous (@Prod.fst ℝ (ℝ × ℝ)) := continuous_fst
  have y : Continuous c := by unfold c closing; fun_prop
  have z : Continuous (fun a : Triple => 1-2*a.1-c a) := by fun_prop
  have w : Continuous (fun a : Triple => 1-a.1-2*c a) := by fun_prop
  have v : Continuous (fun a : Triple => (1-a.1)^2-4*(a.2.1-a.1)) := by fun_prop
  filter_upwards [(x.tendsto u.val).eventually (lt_mem_nhds g),
    (y.tendsto u.val).eventually (lt_mem_nhds b),(z.tendsto u.val).eventually (lt_mem_nhds l),
    (w.tendsto u.val).eventually (lt_mem_nhds r),(v.tendsto u.val).eventually (lt_mem_nhds j)]
    with a ga ba la ra ja
  apply kerr_data ga ba la ra
  unfold c closing
  linear_combination (1/4)*Real.sq_sqrt (le_of_lt ja)

#print axioms kerr_values
#print axioms kerr_data
#print axioms kerr_open
end PC3461.Nodal
end
