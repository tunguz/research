import Comparison

/- An elementary arc lemma. Join two injective arcs at the last contact with the second one. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

def Arc (x y : X) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → X), a ≤ b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧
    f a = x ∧ f b = y

variable {x y z : X}

theorem Arc.flip (h : Arc x y) : Arc y x := by
  obtain ⟨a,b,f,h,cf,hf,rfl,rfl⟩ := h
  have m : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    simpa using And.intro (neg_le_neg ht.2) (neg_le_neg ht.1)
  exact ⟨-b,-a,fun t => f (-t),neg_le_neg h,cf.comp
    continuous_neg.continuousOn m,fun _ hu _ hv e =>
      neg_injective (hf (m hu) (m hv) e),by simp,by simp⟩

theorem Arc.join [T2Space X] (h : Arc x y) (k : Arc y z) : Arc x z := by
  obtain ⟨a,b,f,hab,cf,hf,ax,by'⟩ := h
  obtain ⟨c,d,g,hcd,cg,hg,cy,dz⟩ := k
  let S := Icc c d ∩ g ⁻¹' (f '' Icc a b)
  have cp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cg.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn cf).isClosed)
    inter_subset_left
  have nc : c ∈ S := ⟨left_mem_Icc.mpr hcd,b,right_mem_Icc.mpr hab,by'.trans cy.symm⟩
  obtain ⟨t,⟨ht,s,hs,e⟩,endpt⟩ := cp.exists_isGreatest ⟨c,nc⟩
  let B := d-t+s
  have hb : s ≤ B := by unfold B; linarith [ht.2]
  let p (u : ℝ) := if u ≤ s then f u else g (u-s+t)
  have l : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have r : MapsTo (fun u => u-s+t) (Icc s B) (Icc c d) := by
    rintro u ⟨us,ub⟩
    unfold B at ub
    dsimp
    constructor <;> linarith [ht.1]
  have L : EqOn p f (Icc a s) := fun _ hu => ite_eq_left hu.2
  have R : EqOn p (fun u => g (u-s+t)) (Icc s B) := by
    intro u hu
    rcases hu.1.eq_or_lt with h|h
    · subst u
      simp [p,e]
    exact ite_eq_right h.not_ge
  have A := (cf.mono l).congr L
  have C : ContinuousOn p (Icc s B) :=
    (cg.comp (by fun_prop : ContinuousOn (fun u => u-s+t) (Icc s B)) r).congr R
  have cont := A.union_of_isClosed C isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc hs.1 hb] at cont
  refine ⟨a,B,p,hs.1.trans hb,cont,?_,(L (left_mem_Icc.mpr hs.1)).trans ax,?_⟩
  · have cross {u v : ℝ} (hu : u ∈ Icc a s) (hv : v ∈ Icc s B) (eq : p u = p v) : u = v := by
      have h : f u = g (v-s+t) := (L hu).symm.trans (eq.trans (R hv))
      have he := endpt (show v-s+t ∈ S from ⟨r hv,u,l hu,h⟩)
      have j : v = s := by linarith [hv.1]
      subst v
      rw [sub_self,zero_add] at h
      exact hf (l hu) hs (h.trans e.symm)
    intro u hu v hv eq
    rcases le_total u s with us|us <;> rcases le_total v s with vs|vs
    · exact hf (l ⟨hu.1,us⟩) (l ⟨hv.1,vs⟩)
        ((L ⟨hu.1,us⟩).symm.trans (eq.trans (L ⟨hv.1,vs⟩)))
    · exact cross ⟨hu.1,us⟩ ⟨vs,hv.2⟩ eq
    · exact (cross ⟨hv.1,vs⟩ ⟨us,hu.2⟩ eq.symm).symm
    · have h := hg (r ⟨us,hu.2⟩) (r ⟨vs,hv.2⟩)
        ((R ⟨us,hu.2⟩).symm.trans (eq.trans (R ⟨vs,hv.2⟩)))
      dsimp at h
      linarith
  · rw [R (right_mem_Icc.mpr hb)]
    simp [B,dz]

theorem everywhere [PreconnectedSpace X] [T2Space X]
    (h : ∀ x : X, ∀ᶠ y in 𝓝 x, Arc x y) (p q : X) : Arc p q :=
  PreconnectedSpace.induction₂' Arc
    (fun x => (h x).mono (fun _ k => ⟨k,k.flip⟩)) ⟨fun _ _ _ => Arc.join⟩ p q

#print axioms Arc.flip
#print axioms Arc.join
#print axioms everywhere
end PC3461.Line
end
