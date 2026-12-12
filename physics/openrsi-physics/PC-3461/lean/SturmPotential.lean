import SturmConjugate
import SturmTransport

/- Symmetrized scalar potential. Tilt now occurs only through the
parameter r=d². The first coefficient grows and the coefficient of
the negative square decreases as r increases. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def divisor (r x : ℝ) := (1-x^2)*(1-r*x^2)
def plus (r x : ℝ) := (1+r)/divisor r x
def minus (r x : ℝ) := (1-r)/divisor r x
def potential (b r x : ℝ) := shift b*plus r x-8*x^2*minus r x^2

variable {b t d r x : ℝ}

theorem interior_sq (i : x ∈ Global.J) : x^2<1 := by nlinarith [i.1,i.2]

theorem divisor_pos (p : r<1) (i : x ∈ Global.J) : 0<divisor r x :=
  mul_pos (sub_pos.mpr (interior_sq i)) (sub_pos.mpr
    ((mul_le_of_le_one_left (sq_nonneg x) p.le).trans_lt (interior_sq i)))

theorem Choice.shape (h : Choice t d) (i : x ∈ Global.J) :
    Bifurcation.shape t (mob d x)=
      (1-d^2)^2*divisor (d^2) x/((1+d^2)*lin d x^4) := by
  rw [h.eq]
  unfold Bifurcation.shape incline mob divisor
  field_simp [(h.den (Ioo_subset_Icc_self i)).ne']
  unfold lin
  ring

theorem Choice.center (h : Choice t d) (i : x ∈ Global.J) :
    Bifurcation.center t (mob d x)= -2*x*(1-d^2)^2/((1+d^2)*lin d x^2) := by
  rw [h.eq]
  unfold Bifurcation.center incline mob
  field_simp [(h.den (Ioo_subset_Icc_self i)).ne']
  unfold lin
  ring

theorem Choice.potential (h : Choice t d) (i : x ∈ Global.J) (b : ℝ) :
    moveV d (initial b t) x=Bifurcation.potential b (d^2) x := by
  have p := (h.den (Ioo_subset_Icc_self i)).ne'
  have q := (divisor_pos h.sq i).ne'
  have s := (sub_pos.mpr h.sq).ne'
  have y : jac d x^2/Bifurcation.shape t (mob d x)=plus (d^2) x := by
    rw [jac,h.shape i,plus]
    field_simp [p,q,s]
  have w : jac d x*(Bifurcation.center t (mob d x)/Bifurcation.shape t (mob d x))= -2*x*minus (d^2) x := by
    rw [jac,h.shape i,h.center i,minus]
    field_simp [p,q,s]
  rw [moveV,initial,Bifurcation.potential,← y,
    show 8*x^2*minus (d^2) x^2=2*(-2*x*minus (d^2) x)^2 by ring,← w]
  ring

theorem symmetrize {u : Root} {n : ℕ} (h : Region b t) (v : u.val=param b t 0)
    (r' : Nodal.Resonant u n) (c : Choice t d) :
    ∃ f j, Dirichlet (potential b (d^2)) f j ∧ (nodes f).ncard=n := by
  obtain ⟨f,j,m,a,k,l⟩ := h.normalized v r'
  obtain ⟨r,o⟩ := m.dirichlet h a k
  have y := r.transport c
  refine ⟨_,_,⟨⟨y.c,y.d,y.first,?_⟩,y.left,y.right,y.fin⟩,?_⟩
  · intro x i
    rw [← c.potential i b]
    exact y.second _ i
  rw [(c.nodes _).ncard_eq,o,l]

#print axioms Choice.potential
#print axioms symmetrize
end PC3461.Bifurcation
end
