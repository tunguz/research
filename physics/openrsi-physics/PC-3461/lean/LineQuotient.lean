import LineResult
import ActionGeneral
import OrbitPrincipal

/- From the actual local quotient sections to interval charts with lifts and primitive stabilizers. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {q : H → X} (h : Action.Quotient q)

structure Box (q : H → X) (x : X) (u : ℝ → H) (a b : ℝ) : Prop where
  patch : Patch (q ∘ u) a b
  mem : (q ∘ u) '' Icc a b ∈ 𝓝 x
  cont : ContinuousOn u (Icc a b)

def FreeAt (p : H) := ∀ t : Torus, t +ᵥ p = p → t = 0
def AxisAt (p : H) (P : Rod) :=
  IsCoprime P.1 P.2 ∧ ∀ t : Torus, t +ᵥ p = p ↔ ∃ s, circle P s = t

def EdgeAt (p : H) := (∃ P, AxisAt p P) ∨ ∀ t : Torus, t +ᵥ p = p → (2:ℤ) • t = 0

omit [AddAction Torus H] in
theorem box_lift [T2Space X] {u : ℝ → H} {a b : ℝ} {x : X} (c : Box q x u a b) :
    ∃ U ∈ 𝓝 x, ∃ f : X → H, ContinuousOn f U ∧ ∀ y ∈ U, q (f y) = y := by
  let g := Function.invFunOn (q ∘ u) (Icc a b)
  have p := c.patch
  have e (t) (ht : t ∈ Icc a b) : g ((q ∘ u) t) = t :=
    p.inj.leftInvOn_invFunOn ht
  have m : MapsTo g ((q ∘ u) '' Icc a b) (Icc a b) := by
    rintro _ ⟨t,ht,rfl⟩
    rwa [e _ ht]
  refine ⟨_,c.mem,u ∘ g,c.cont.comp (inverse_cont isCompact_Icc p.cont g e) m,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [Function.comp_apply (f:=u),e _ ht]
  rfl

include h in
theorem shrink {p : H} (s : Action.GeneralLocal q p) :
    ∃ (u : ℝ → H) (a b : ℝ), Box q (q p) u a b ∧ u 0=p ∧
     ((0 ∈ Ioo a b ∧ FreeAt p) ∨ (a=0 ∧ EdgeAt p)) := by
  obtain ⟨r,hr,u,e,d⟩ := s
  rcases d with ⟨z,f⟩|⟨z,m,_⟩
  · have L : Icc (-r/2) (r/2) ⊆ Ioo (-r) r := by
      rintro _ ⟨l,b⟩; constructor <;> linarith
    have o := z.2.2 _ (isOpen_Ioo (a:=-r/2) (b:=r/2))
    rw [inter_eq_self_of_subset_right (Ioo_subset_Icc_self.trans L)] at o
    have j : (0:ℝ) ∈ Ioo (-r/2) (r/2) := by constructor <;> linarith
    have n : q p ∈ (q ∘ u) '' Ioo (-r/2) (r/2) := ⟨0,j,congrArg q e⟩
    refine ⟨u,-r/2,r/2,⟨⟨by linarith,(z.continuous h).mono L,z.2.1.mono L,o⟩,
      mem_of_superset (o.mem_nhds n) (image_mono Ioo_subset_Icc_self),z.1.mono L⟩,e,
      Or.inl ⟨j,?_⟩⟩
    rw [← e]
    exact f 0 (L (Ioo_subset_Icc_self j))
  have L : Icc 0 (r/2) ⊆ Ico 0 r := by rintro _ ⟨l,b⟩; exact ⟨l,by linarith⟩
  have o := z.2.2 _ (isOpen_Ioo (a:=0) (b:=r/2))
  rw [inter_eq_self_of_subset_right (Ioo_subset_Icc_self.trans L)] at o
  have v := z.2.2 _ (isOpen_Iio (a:=r/2))
  have n : q p ∈ (q ∘ u) '' (Ico 0 r ∩ Iio (r/2)) :=
    ⟨0,⟨⟨le_rfl,hr⟩,half_pos hr⟩,congrArg q e⟩
  refine ⟨u,0,r/2,⟨⟨half_pos hr,(z.continuous h).mono L,z.2.1.mono L,o⟩,
    mem_of_superset (v.mem_nhds n) (image_mono ?_),z.1.mono L⟩,e,Or.inr ⟨rfl,m⟩⟩
  exact fun t ht => ⟨ht.1.1,(show t < r/2 from ht.2).le⟩

include h in
theorem classify [T2Space X] (l : Lifts X) {p : H} (s : Action.GeneralLocal q p) :
    (Center (q p) ∧ FreeAt p) ∨ (EndPoint (q p) ∧ EdgeAt p) := by
  obtain ⟨u,a,b,c,e,j⟩ := shrink h s
  rcases j with ⟨k,f⟩|⟨rfl,ax⟩
  · exact Or.inl ⟨⟨_,_,_,c.patch,0,k,congrArg q e⟩,f⟩
  obtain ⟨d,atd,w⟩ := At.of_box l c.patch c.mem
  refine Or.inr ⟨⟨d,atd,?_⟩,ax⟩
  have hh := w 0 (left_mem_Icc.mpr c.patch.lt.le)
  simpa [unit,e] using hh

#print axioms box_lift
#print axioms shrink
#print axioms classify
end PC3461.Line
end
