import BifurcationCoordinates

/- Local classification in the shooting data topology. The two
coordinates on the extra family are the affine tilt coordinate and
the excess in K above the Kerr expression at the initial axis.
The latter is a signed coordinate even for odd mode number. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Branch (u : Root) (n : ℕ) (b t : ℝ) (B : ℝ × ℝ → ℝ) : Prop extends Sheet b t B where
  region : Region b t
  point : u.val=param b t 0
  inverse : AnalyticAt ℝ coords u.val ∧ coords u.val=(b,t,0)
  original : ∀ᶠ z in 𝓝 u.val,
    Bifurcation.data (coords z)=z ∧ (z ∈ roots ↔ (coords z).2.2=0 ∨ (coords z).1=B (coords z).2)
  parametrization : AnalyticAt ℝ (family B) (t,0) ∧ family B (t,0)=u.val
  solutions : ∀ᶠ y in 𝓝 (t,(0:ℝ)), coords (family B y)=(B y,y) ∧
    ∃ v : Root, v.val=family B y ∧ v ∈ Nodal.regularClosure ∧ Nodal.index v=n ∧
      (Nodal.nonlinear v ↔ y.2≠0) ∧ (y.2≠0 → Nodal.order v=n) ∧
      (y.2=0 → Nodal.Resonant v n)

variable {b t : ℝ} {u : Root} {n : ℕ} {B : ℝ × ℝ → ℝ}

theorem Sheet.original (s : Sheet b t B) (h : Region b t) :
    ∀ᶠ z in 𝓝 (param b t 0), Bifurcation.data (coords z)=z ∧
      (z ∈ roots ↔ (coords z).2.2=0 ∨ (coords z).1=B (coords z).2) := by
  have v := (h.analytic_coords 0).continuousAt.tendsto
  rw [h.coords_param] at v
  filter_upwards [h.inverse 0,v.eventually s.exact] with z i j
  refine ⟨i.2,?_⟩
  exact (show z ∈ roots ↔ Bifurcation.data (coords z) ∈ roots by rw [i.2]).trans j.2

theorem Sheet.in_closure (s : Sheet b t B) (h : Region b t) :
    ∀ᶠ y in 𝓝 (t,(0:ℝ)), coords (family B y)=(B y,y) ∧
      ∀ v : Root, v.val=family B y → v ∈ Nodal.regularClosure := by
  have q := s.analytic.continuousAt.tendsto.prodMk_nhds continuous_fst.continuousAt.tendsto
  rw [s.center] at q
  filter_upwards [q.eventually h.near,q.eventually s.trace,s.data.2.2] with y j o v
  refine ⟨j.coords_param _,?_⟩
  intro w e
  by_cases l : y.2=0
  · have k : w.val=param (B y) y.1 0 := e.trans (congrArg (param (B y) y.1) l)
    exact (j.exact_resonance k).mpr (o.mpr (congrArg B (Prod.ext rfl l)))
  exact Nodal.inside ((v.2 _ e).mpr l)

theorem Sheet.branch (s : Sheet b t B) (h : Region b t) (e : u.val=param b t 0) :
    Branch u (Nodal.index u) b t B := by
  obtain ⟨a,v,y⟩ := s.data
  have f := v.trans e.symm
  refine ⟨s,h,e,by rw [e]; exact ⟨h.analytic_coords _,h.coords_param _⟩,
    by rw [e]; exact s.original h,⟨a,f⟩,?_⟩
  obtain ⟨U,j,k⟩ := (mem_nhds_subtype roots u _).mp (Nodal.index_near (s.closure e))
  have q := a.continuousAt.tendsto
  rw [f] at q
  filter_upwards [s.in_closure h,y,q.eventually j] with w i l m
  let z : Root := ⟨family B w,l.1⟩
  have c := i.2 z rfl
  have g : Nodal.index z=Nodal.index u := k (show z ∈ Subtype.val ⁻¹' U from m) c
  exact ⟨i.1,z,rfl,c,g,l.2 _ rfl,
    fun p => (Nodal.index_live ((l.2 z rfl).mpr p)).symm.trans g,
    fun _ => g ▸ (Nodal.limit_obstruction c).1⟩

theorem Region.branch (h : Region b t) (e : u.val=param b t 0) (p : Nodal.Resonant u n) :
    ∃ B, Branch u n b t B := by
  obtain ⟨B,s⟩ := h.sheet (h.resonance e p)
  rw [h.unique e p (Nodal.limit_obstruction (s.closure e)).1]
  exact ⟨B,s.branch h e⟩

theorem classification (k : ¬Nodal.nonlinear u) :
    (u ∈ Nodal.regularClosure ↔ ∃ n, Nodal.Resonant u n) ∧
    ∀ m, Nodal.Resonant u m ↔ ∃ B, Branch u m (coords u.val).1 (coords u.val).2.1 B := by
  obtain ⟨h,e⟩ := kerr_coords k
  refine ⟨⟨fun i => ⟨_,(Nodal.limit_obstruction i).1⟩,?_⟩,
    fun _ => ⟨h.branch e,?_⟩⟩
  · rintro ⟨n,r⟩
    exact (h.exact_resonance e).mpr (h.resonance e r)
  rintro ⟨B,j⟩
  obtain ⟨v,p,_,_,_,_,d⟩ := j.solutions.self_of_nhds.2
  have q := Subtype.ext (p.trans j.parametrization.2)
  exact q ▸ d rfl

theorem seed_coords (n : ℕ) : Region (1-3*Sturm.mass n) 0 ∧
    (Sturm.seed n).val=param (1-3*Sturm.mass n) 0 0 := by
  obtain ⟨p,q⟩ := Sturm.mass_range n
  refine ⟨⟨by linarith,by norm_num,by unfold mid; rw [mul_zero,abs_zero]; linarith⟩,?_⟩
  simp only [Sturm.seed,param,spin,nearG,nearP,mid,Sturm.level,Nodal.kerr]
  congr 1 <;> ring_nf

theorem every_order (n : ℕ) :
    ∃ B, Branch (Sturm.seed n) n (1-3*Sturm.mass n) 0 B :=
  (seed_coords n).1.branch (seed_coords n).2 (Sturm.homogeneous n)

#print axioms classification
#print axioms every_order
end PC3461.Bifurcation
end
