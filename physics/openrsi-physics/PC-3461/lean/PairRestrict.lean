import PairDisk

/- The pair test in solid-torus coordinates sees only the section
metric and the one-form. It has no warp or torus-action hypothesis. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space} {s ψ t χ : ℝ} {x y : T}
    {f : T → T} {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} {φ : Horizon q ≃ₜ Horizon w}

def Represents (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (φ : Horizon q → Horizon w)
    (s ψ t χ : ℝ) (f : T → T) (x : T) :=
  ∀ᶠ z in 𝓝 x, project w t χ (f z) = φ (project q s ψ z)

def Preserves (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ)
    (φ : Horizon q → Horizon w) : Prop :=
  ∀ s ψ t χ : ℝ, s^2=1 → t^2=1 → ∀ (A : Atlas.Filling a s) (B : Atlas.Filling b t),
  ∀ x ∈ solid, ∀ f : T → T, ContinuousAt f x → f x ∈ solid → Represents q w φ s ψ t χ f x →
    ContDiffAt ℝ ∞ f x ∧ EqAt A.field B.field f x

theorem surj (y : Horizon q) : ∃ s ψ : ℝ, s^2=1 ∧ y ∈ project q s ψ '' solid := by
  obtain ⟨s,ψ,hs,z,hz,e⟩ := Atlas.surj (q:=q) (0,0,y)
  exact ⟨s,ψ,hs,Cone.tail z,hz,congrArg (fun z => z.2.2) e⟩

theorem lift (hx : x ∈ solid) (hy : y ∈ solid)
    (hit : project w t χ y = φ (project q s ψ x)) :
    ∃ g : T → T, ContinuousAt g x ∧ g x = y ∧ Represents q w φ s ψ t χ g x := by
  have hz : Atlas.project w t χ (Cone.inc y) = promote φ (Atlas.project q s ψ (Cone.inc x)) :=
    congrArg (fun z => ((0:ℝ),(0:ℝ),z)) hit
  obtain ⟨F,c,hf,h⟩ := Atlas.lift hx hy hz
  refine ⟨Cone.tail ∘ F ∘ Cone.inc,Cone.tail.continuous.continuousAt.comp
    (c.comp Cone.inc.continuous.continuousAt),congrArg Cone.tail hf,?_⟩
  filter_upwards [Cone.inc.continuous.continuousAt.eventually h] with z he
  exact congrArg (fun u => u.2.2) he

theorem Preserves.reg (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : Preserves a b q w φ) : Reg a b q w φ := by
  rintro x hx ⟨y,hy,e⟩
  obtain ⟨s,ψ,hs,h1⟩ := Atlas.covered (angularPoint a x)
  obtain ⟨t,χ,ht,h2⟩ := Atlas.covered (angularPoint b y)
  obtain ⟨h3,e3⟩ := enter_rep q h1
  obtain ⟨h4,e4⟩ := enter_rep w h2
  obtain ⟨g,cg,eg,rep⟩ := lift (φ:=φ) h3 h4 (e4.trans (e.trans (congrArg φ e3.symm)))
  let A := Atlas.resolve ha hs
  let B := Atlas.resolve hb ht
  let U := enter a s ψ
  let z := g (U x)
  have hz : z ∈ solid := by rw [show z = _ from eg]; exact h4
  have nz : 0 < Disk.t (plane z) := by
    apply (Atlas.interior hb w ht χ (show Cone.inc z ∈ Atlas.dom from hz)).mp
    refine ⟨Cone.inc y,hy,?_⟩
    exact congrArg (fun u => ((0:ℝ),(0:ℝ),u))
      (show pi b w y = project w t χ z by rw [show z = _ from eg,e4])
  let ρ := (Disk.cart (plane z)).arg
  let V := leave b t ρ χ
  have sg := (iso _ _ _ _ hs ht A B _ h3 g cg hz rep).1
  have su := enter_smooth hx h1
  have sv := leave_smooth b t χ (Disk.slit nz)
  have cx := (sg.comp x su).continuousAt
  have nt : ∀ᶠ u in 𝓝 x, u ∈ dom ∧ angularPoint a u ∈ Disk.range s ψ ∧
      g (U u) ∈ solid ∧ 0 < Disk.t (plane (g (U u))) ∧
      Disk.moved ρ (plane (g (U u))) ∈ Complex.slitPlane ∧
      ContinuousAt g (U u) ∧ Represents q w φ s ψ t χ g (U u) := by
    have eg' := ((sg.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
    filter_upwards [enter_near hx h1,cx.eventually (leave_near hz nz (Disk.slit nz)),
      su.continuousAt.eventually eg',su.continuousAt.eventually rep.eventually_nhds] with u l m d f
    exact ⟨l.1,l.2,m.1,m.2.1,m.2.2,d.continuousAt,f⟩
  refine ⟨V ∘ g ∘ U,⟨hx,Atlas.reg_band b ht ρ χ hz nz,
    (sv.comp x (sg.comp x su)).of_le (by simp),?_⟩,?_⟩
  · filter_upwards [nt] with u hu
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hu
    have hU := (enter_rep q h1).1
    have hV : V (g (U u)) ∈ dom := Atlas.reg_band b ht ρ χ h2 h3
    obtain ⟨sm,pres⟩ := iso _ _ _ _ hs ht A B _ hU g h5 h2 h6
    have du := (enter_smooth h0 h1).differentiableAt (by simp)
    have dg := sm.differentiableAt (by simp)
    have dv := (leave_smooth b t χ h4).differentiableAt (by simp)
    exact chart_eq fa fb h0 hV (((enter_pull A fa ha hs h0 h1).comp pres du dg).comp
      (leave_pull B fb ht χ h2 h3 h4) (dg.comp u du) dv)
  filter_upwards [nt] with u hu
  have h' := hu.2.2.2.2.2.2.self_of_nhds
  exact (leave_rep hb w ht ρ χ hu.2.2.1).trans
    (h'.trans (congrArg φ (enter_rep q hu.2.1).2))

#print axioms surj
#print axioms lift
#print axioms Preserves.reg
end PC3461.Pair
end
