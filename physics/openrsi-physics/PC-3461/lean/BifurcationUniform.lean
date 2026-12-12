import BifurcationFields

/- Exact bifurcation and classification for uniform convergence of
the original warp profiles on [-1,1]. The approaching family uses
only actual solutions, and convergence of G alone forces convergence
of every derivative of G,P,Q and of K. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal
open scoped ContDiff

variable {G P Q : ℝ → ℝ} {K : ℝ}

def recordG (m : Global.Model K G P Q) : C(Global.I,ℝ) :=
  ⟨fun x => G x.val,m.cg.continuousOn.domRestrict⟩

def recordD {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f Global.I) (n : ℕ) : C(Global.I,ℝ) :=
  ⟨fun x => iteratedDerivWithin n f Global.I x.val,
    (h.continuousOn_iteratedDerivWithin (by simp)
      (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1))).domRestrict⟩

def identify (m : Global.Model K G P Q) (p : 0<K) : Root :=
  ⟨(G (-1),P (-1),K),by
    obtain ⟨_,_,_,t⟩ := Global.realize m p
    exact Catalog.admissible t⟩

def nonaffineProfiles := {F : C(Global.I,ℝ) |
  ∃ (K : ℝ) (G P Q : ℝ → ℝ) (m : Global.Model K G P Q), 0<K ∧
    (¬ ∃ μ s : ℝ, EqOn G (Kerr.G μ s) Global.I) ∧ recordG m=F}

theorem identify_G (m : Global.Model K G P Q) (p : 0<K) :
    profile (identify m p)=recordG m := by
  ext x
  exact (represents_model (identify m p) m rfl rfl).1 x.property

theorem identify_D (m : Global.Model K G P Q) (p : 0<K) (n : ℕ) :
    jointG.map n (identify m p)=recordD m.cg n ∧
    jointP.map n (identify m p)=recordD m.cp n ∧
    jointQ.map n (identify m p)=recordD m.cq n := by
  obtain ⟨a,b,c⟩ := represents_model (identify m p) m rfl rfl
  exact ⟨ContinuousMap.ext (fun x => iteratedDerivWithin_congr a x.property),
    ContinuousMap.ext (fun x => iteratedDerivWithin_congr b x.property),
    ContinuousMap.ext (fun x => iteratedDerivWithin_congr c x.property)⟩

theorem identify_affine (m : Global.Model K G P Q) (p : 0<K) :
    ¬Nodal.nonlinear (identify m p) ↔ ∃ μ s : ℝ, EqOn G (Kerr.G μ s) Global.I := by
  obtain ⟨_,_,_,t⟩ := Global.realize m p
  rw [show (¬Nodal.nonlinear (identify m p)) ↔ (Catalog.point t).onKerr from not_not]
  exact Catalog.polynomial t

theorem identify_fixed (u : Root) : identify (fixed u).1 (twist u)=u := by
  have l : fixedG u (-1)=u.val.1 := by
    rw [fixedG,Function.comp_apply,here_left]
    exact (prof u).first
  have j : fixedP u (-1)=u.val.2.1 := by
    rw [fixedP,Function.comp_apply,here_left]
    exact (prof u).second
  exact Subtype.ext (Prod.ext l (Prod.ext j rfl))

theorem actual_profiles : nonaffineProfiles=profile '' Nodal.live := by
  ext F
  constructor
  · rintro ⟨_,_,_,_,m,p,h,rfl⟩
    exact ⟨identify m p,not_not.mp (fun l => h ((identify_affine m p).mp l)),identify_G m p⟩
  rintro ⟨u,i,rfl⟩
  refine ⟨_,_,_,_,(fixed u).1,twist u,?_,?_⟩
  · rw [← identify_affine (fixed u).1 (twist u),identify_fixed]
    exact not_not.mpr i
  exact (identify_G (fixed u).1 (twist u)).symm.trans (congrArg profile (identify_fixed u))

theorem uniform_closure (m : Global.Model K G P Q) (p : 0<K)
    (a : ∃ μ s : ℝ, EqOn G (Kerr.G μ s) Global.I) :
    recordG m ∈ closure nonaffineProfiles ↔
      ∃ n, |(coords (G (-1),P (-1),K)).2.1| < cut n ∧
        (coords (G (-1),P (-1),K)).1=graph n (coords (G (-1),P (-1),K)).2.1 := by
  have e := affine_closure ((identify_affine m p).mpr a)
  rw [Nodal.regularClosure,profile_embedding.closure_eq_preimage_closure_image,
    mem_preimage,identify_G,← actual_profiles] at e
  exact e

theorem convergence_model {α : Type*} {s : Filter α} {k : α → ℝ} {g f q : α → ℝ → ℝ}
    (M : ∀ y, Global.Model (k y) (g y) (f y) (q y)) (p : ∀ y, 0<k y)
    (m : Global.Model K G P Q) (v : 0<K)
    (h : Tendsto (fun y => recordG (M y)) s (𝓝 (recordG m))) :
    Tendsto k s (𝓝 K) ∧ ∀ n : ℕ,
      Tendsto (fun y => recordD (M y).cg n) s (𝓝 (recordD m.cg n)) ∧
      Tendsto (fun y => recordD (M y).cp n) s (𝓝 (recordD m.cp n)) ∧
      Tendsto (fun y => recordD (M y).cq n) s (𝓝 (recordD m.cq n)) := by
  have d : Tendsto (fun y => identify (M y) (p y)) s (𝓝 (identify m v)) := by
    apply convergence.mp
    simpa only [identify_G] using! h
  refine ⟨((show Continuous (fun u : Root => u.val.2.2) by fun_prop).tendsto _).comp d,?_⟩
  intro n
  have l := ((jointG.map_cont n).tendsto _).comp d
  have r := ((jointP.map_cont n).tendsto _).comp d
  have z := ((jointQ.map_cont n).tendsto _).comp d
  have o (y : α) := identify_D (M y) (p y) n
  simp only [Function.comp_def,(identify_D m v n).1,(identify_D m v n).2.1,(identify_D m v n).2.2,
    fun y => (o y).1,fun y => (o y).2.1,fun y => (o y).2.2] at l r z
  exact ⟨l,r,z⟩

#print axioms uniform_closure
#print axioms convergence_model
end PC3461.Bifurcation
end
