import SturmRaising

/- The exact homogeneous resonance sequence for the original shooting
data. Both the obstruction and the existence of a regular mode of every
order are proved here. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Sturm
open Nodal Match Negative

def degree (n : ℕ) : ℝ := (n:ℝ)*(n+7)
def mass (n : ℕ) : ℝ := (degree n+6)/(3*degree n+28)
def level (n : ℕ) : ℝ := 8*mass n ^ 3*(1-mass n)^2*(1-2*mass n)

theorem mass_range (n : ℕ) : 0 < mass n ∧ mass n<1/3 := by
  have h : 0≤degree n := by unfold degree; positivity
  unfold mass
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem mass_eq (m : ℝ) (n : ℕ) :
    6-28*m= -(1-3*m)*n*((n:ℝ)+2*(3:ℕ)+1) ↔ m=mass n := by
  have h : 0≤degree n := by unfold degree; positivity
  rw [mass,eq_div_iff (show 3*degree n+28≠0 by positivity)]
  unfold degree
  push_cast
  constructor <;> intro e <;> linear_combination -e

variable {u : Root} {n : ℕ} {m : ℝ}

theorem spectrum (g : EqOn (warp u) (fun _ => m) (segment u)) :
    Resonant u n ↔ m=mass n := by
  let β := 1-3*m
  have q : Quadratic 0 (extent u) β (area u) := by
    refine ⟨pos u,smooth_q u,fun _ i => pq u i,(prof u).sys.qa,(prof u).sys.qb,?_⟩
    intro x i
    apply ((prof u).sys.acc x i).congr_deriv
    have e : (prof u).g x=m := g (Ioo_subset_Icc_self i)
    rw [e]
    unfold β
    ring
  rw [← mass_eq]
  constructor
  · rintro ⟨W,s,_,_,d,_,c,z⟩
    have w : Wave 0 (extent u) (area u) 3 (6-28*m) W := by
      apply of_flux q s
      intro x i
      have a := d x i
      rwa [g (Ioo_subset_Icc_self i)] at a
    exact w.spectrum q c z
  intro e
  have t := (mass_eq m n).mp e
  have p : 0<β := by unfold β; linarith [(mass_range n).2]
  obtain ⟨W,w,l,r,c,z,d⟩ := (exact_spectrum q (k:=3) (μ:=6-28*m) (n:=n)
    (prof u).sys.la.ne' (prof u).sys.lb.ne p).mpr e
  refine ⟨W,w.smooth,l,r,?_,d,c,z⟩
  intro x i
  rw [g (Ioo_subset_Icc_self i)]
  apply (((flux_eq q w.smooth).mp w) x i).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds i] with y j
  exact congrArg (area u y ^ 4*·) (D_eq j).symm

theorem affine (h : ¬nonlinear u) :
    EqOn (warp u) (fun x => u.val.1+(u.val.2.1-2*u.val.1*(1-u.val.1))*x) (segment u) := by
  obtain ⟨d,v,y,e,_⟩ := realize (prof u).sys (twist u)
  obtain ⟨a,s,f⟩ := (NegativeAffine.affine_iff v y).mpr (by
    rw [e,NegativeJet.second_zero_iff (prof u).sys (prof u).slope,(prof u).first,(prof u).second]
    exact not_not.mp h)
  rw [e] at f
  have i := left_mem_Icc.mpr (prof u).sys.ordered.le
  have aa : a=u.val.1 := by simpa using (f i).symm.trans (prof u).first
  have j := NegativeJet.first (prof u).sys (prof u).slope
  rw [derivWithin_congr f (f i),(prof u).first,(prof u).second] at j
  have t := (((hasDerivAt_id' (0:ℝ)).const_mul s).const_add a).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (prof u).sys.ordered _ i)
  rw [t,mul_one] at j
  rw [j,aa] at f
  exact f

theorem seed_data (n : ℕ) : Admissible (mass n) (2*mass n*(1-mass n)) (level n) := by
  obtain ⟨p,q⟩ := mass_range n
  rw [show level n=kerr (mass n) (2*mass n*(1-mass n)) by unfold level kerr; ring]
  exact kerr_data p p (by linarith) (by linarith) (by ring)

def seed (n : ℕ) : Root := ⟨(mass n,2*mass n*(1-mass n),level n),seed_data n⟩

theorem seed_affine (n : ℕ) : ¬nonlinear (seed n) := by
  intro h
  apply h
  change level n=kerr (mass n) (2*mass n*(1-mass n))
  unfold level kerr
  ring

theorem seed_profile (n : ℕ) : EqOn (warp (seed n)) (fun _ => mass n) (segment (seed n)) := by
  intro x i
  have h := affine (seed_affine n) i
  simpa only [seed,sub_self,zero_mul,add_zero] using h

theorem homogeneous (n : ℕ) : Resonant (seed n) n := (spectrum (seed_profile n)).mpr rfl

theorem threshold (p : u ∈ regularClosure) (g : EqOn (warp u) (fun _ => m) (segment u)) :
    m=mass (Nodal.index u) := (spectrum g).mp (limit_obstruction p).1

#print axioms spectrum
#print axioms affine
#print axioms homogeneous
#print axioms threshold
end PC3461.Sturm
end
