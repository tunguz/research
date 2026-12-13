import DoroPilot.SplittingTriality

/-!
# Minimal normal factors of a finite group with triality

An orbit of a minimal normal subgroup generates an S-simple group. The images under
the rotation consist of at most three factors. A disjoint reflected orbit is impossible
in a nonabelian S-simple group.
-/

namespace Doro.TrialityFactors
open Subgroup
variable {B : Type*} [Group B]

abbrev image (a : MulAut B) (N : Subgroup B) := N.map a.toMonoidHom

def FrameSimple (r s : MulAut B) : Prop :=
  ∀ N : Subgroup B, N.Normal → (∀ x ∈ N, r x ∈ N) → (∀ x ∈ N, s x ∈ N) → N = ⊥ ∨ N = ⊤

structure MinimalNormal (N : Subgroup B) : Prop where
  normal : N.Normal
  nonzero : N ≠ ⊥
  minimal : ∀ U : Subgroup B, U.Normal → U ≤ N → U = ⊥ ∨ U = N

theorem exists_minimalNormal [Finite B] [Nontrivial B] : ∃ N : Subgroup B, MinimalNormal N := by
  obtain ⟨N, hm⟩ := exists_minimal_of_wellFoundedLT (fun N : Subgroup B => N.Normal ∧ N ≠ ⊥)
    ⟨⊤,inferInstance,top_ne_bot⟩
  refine ⟨N, hm.prop.1, hm.prop.2, fun U hU hu => ?_⟩
  by_cases e : U = ⊥
  · exact Or.inl e
  · exact Or.inr (le_antisymm hu (hm.le_of_le ⟨hU,e⟩ hu))

theorem MinimalNormal.image {N : Subgroup B} (h : MinimalNormal N) (a : MulAut B) :
    MinimalNormal (image a N) := by
  have := h.normal
  refine ⟨h.normal.map _ a.surjective, ?_, ?_⟩
  · intro he
    apply h.nonzero
    apply (Subgroup.map_injective (f := a.toMonoidHom) a.injective)
    rw [Subgroup.map_bot]
    exact he
  · intro U hU hu
    have t : U.comap a.toMonoidHom ≤ N := by
      rw [← Subgroup.comap_map_eq_self_of_injective (f := a.toMonoidHom) a.injective N]
      exact Subgroup.comap_mono hu
    have eqU := Subgroup.map_comap_eq_self_of_surjective (f := a.toMonoidHom) a.surjective U
    rcases h.minimal _ (hU.comap _) t with e | e
    · exact Or.inl (eqU.symm.trans ((congrArg (Subgroup.map a.toMonoidHom) e).trans
        (Subgroup.map_bot _)))
    · exact Or.inr (eqU.symm.trans (congrArg (Subgroup.map a.toMonoidHom) e))

theorem MinimalNormal.commutes {N M : Subgroup B} (hn : MinimalNormal N)
    (hm : MinimalNormal M) (ne : N ≠ M) : N ≤ centralizer (M : Set B) := by
  have := hn.normal
  have := hm.normal
  have infBot : N ⊓ M = ⊥ := by
    rcases hn.minimal (N ⊓ M) inferInstance inf_le_left with h | h
    · exact h
    have le : N ≤ M := h ▸ inf_le_right
    exact (hm.minimal N hn.normal le).elim (fun e => (hn.nonzero e).elim) (fun e => (ne e).elim)
  apply commutator_eq_bot_iff_le_centralizer.mp
  exact le_bot_iff.mp ((commutator_le_inf N M).trans infBot.le)

theorem pointwise_mem {a : MulAut B} {N : Subgroup B} (h : image a N ≤ N) :
    ∀ x ∈ N, a x ∈ N := fun _ hx => h (mem_map_of_mem _ hx)

theorem center_eq_bot {r s : MulAut B} (h : FrameSimple r s) (hn : ¬ IsMulCommutative B) :
    center B = ⊥ := by
  refine (h (center B) inferInstance ?_ ?_).resolve_right (fun e => hn (center_eq_top_iff.mp e)) <;>
    exact fun x hx => Subgroup.characteristic_iff_le_comap.mp inferInstance _ hx

private theorem image_comp (a b : MulAut B) (N : Subgroup B) :
    image a (image b N) = image (a * b) N := Subgroup.map_map _ _ _

/-- The same dihedral relations act on the lattice of factors. -/
structure FactorFrame (A : Type*) (R S : A → A) : Prop where
  cube : ∀ x, R (R (R x)) = x
  square : ∀ x, S (S x) = x
  flip : ∀ x, S (R x) = R (R (S x))

theorem factorFrame {r s : MulAut B} (h : AutomorphismTriality r s) :
    FactorFrame (Subgroup B) (image r) (image s) := by
  have r3 : r * (r*r) = 1 := by ext x; exact h.cube x
  have s2 : s*s = 1 := by ext x; exact h.square x
  have d : (s*r)*(s*r) = 1 := by ext x; exact h.dihedral x
  have sr : s*r = r*(r*s) := by
    calc s*r = (s*r)*(s*r)*(r*r*s) := by
           rw [mul_assoc (s*r) (s*r), show (s*r)*(r*r*s) = 1 from by
             calc (s*r)*(r*r*s) = s*(r*(r*r))*s := by group
                  _ = 1 := by rw [r3, mul_one, s2], mul_one]
         _ = r*(r*s) := by rw [d,one_mul,mul_assoc]
  have idImage (N : Subgroup B) : image (1 : MulAut B) N = N := Subgroup.map_id N
  constructor
  · intro N
    simp only [image_comp, r3, idImage]
  · intro N
    rw [image_comp,s2,idImage]
  · intro N
    simp only [image_comp,sr]

def cycle {A : Type*} (R : A → A) (x : A) : Set A := {x,R x,R (R x)}

theorem FactorFrame.rotate_mem {A : Type*} {R S : A → A} (h : FactorFrame A R S)
    {x y : A} (hy : y ∈ cycle R x) : R y ∈ cycle R x := by
  rcases hy with rfl | rfl | hy
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ((congrArg R (Set.mem_singleton_iff.mp hy)).trans (h.cube x))

theorem FactorFrame.flip2 {A : Type*} {R S : A → A} (h : FactorFrame A R S) (x : A) :
    S (R (R x)) = R (S x) := by rw [h.flip,h.flip,h.cube]

theorem FactorFrame.reflect_mem {A : Type*} {R S : A → A} (h : FactorFrame A R S)
    {x y : A} (hy : y ∈ cycle R x) : S y ∈ cycle R (S x) := by
  rcases hy with rfl | rfl | hy
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (h.flip x))
  · exact Or.inr (Or.inl ((congrArg S (Set.mem_singleton_iff.mp hy)).trans (h.flip2 x)))

theorem FactorFrame.same_cycle {A : Type*} {R S : A → A} (h : FactorFrame A R S)
    {x y : A} (hy : y ∈ cycle R x) : cycle R y = cycle R x := by
  rcases hy with rfl | rfl | e
  · rfl
  · ext t
    simp only [cycle,Set.mem_insert_iff,Set.mem_singleton_iff,h.cube]
    tauto
  · rw [Set.mem_singleton_iff.mp e]
    ext t
    simp only [cycle,Set.mem_insert_iff,Set.mem_singleton_iff,h.cube]
    tauto

theorem FactorFrame.fixed_factor {A : Type*} {R S : A → A} (h : FactorFrame A R S)
    {x : A} (hx : S x ∈ cycle R x) : ∃ y ∈ cycle R x, S y = y := by
  rcases hx with hx | hx | hx
  · exact ⟨x,Or.inl rfl,hx⟩
  · exact ⟨R (R x),Or.inr (Or.inr rfl),by rw [h.flip2,hx]⟩
  · exact ⟨R x,Or.inr (Or.inl rfl),by rw [h.flip,Set.mem_singleton_iff.mp hx,h.cube]⟩

def part (r : MulAut B) (N : Subgroup B) : Subgroup B := N ⊔ image r N ⊔ image r (image r N)

theorem part_le {r : MulAut B} {N K : Subgroup B} :
    part r N ≤ K ↔ ∀ M ∈ cycle (image r) N, M ≤ K := by
  simp [part,cycle,and_assoc]

theorem le_part {r : MulAut B} {N M : Subgroup B} (hm : M ∈ cycle (image r) N) :
    M ≤ part r N := part_le.mp le_rfl M hm

theorem part_congr {r s : MulAut B} (h : AutomorphismTriality r s)
    {N M : Subgroup B} (hm : M ∈ cycle (image r) N) : part r M = part r N := by
  exact le_antisymm (part_le.mpr fun Q hQ => le_part ((factorFrame h).same_cycle hm ▸ hQ))
    (part_le.mpr fun Q hQ => le_part (((factorFrame h).same_cycle hm).symm ▸ hQ))

theorem image_part {r s : MulAut B} (h : AutomorphismTriality r s) (N : Subgroup B) :
    image r (part r N) = part r N ∧ image s (part r N) = part r (image s N) := by
  have d := factorFrame h
  constructor
  · simp only [part, image, Subgroup.map_sup]
    change _ ⊔ _ ⊔ image r (image r (image r N)) = _
    rw [d.cube]
    ac_rfl
  · simp only [part, image, Subgroup.map_sup]
    change image s N ⊔ image s (image r N) ⊔ image s (image r (image r N)) = _
    rw [d.flip2,d.flip]
    ac_rfl

theorem total {r s : MulAut B} (h : AutomorphismTriality r s) (hs : FrameSimple r s)
    {N : Subgroup B} (hn : MinimalNormal N) : part r N ⊔ part r (image s N) = ⊤ := by
  let H := part r N ⊔ part r (image s N)
  have hNorm (M : Subgroup B) (m : MinimalNormal M) : (part r M).Normal := by
    have := m.normal
    have := (m.image r).normal
    have := ((m.image r).image r).normal
    unfold part
    infer_instance
  have := hNorm N hn
  have := hNorm (image s N) (hn.image s)
  have norm : H.Normal := inferInstanceAs ((part r N ⊔ part r (image s N)).Normal)
  have mapSup (a : MulAut B) (P Q : Subgroup B) : image a (P ⊔ Q) = image a P ⊔ image a Q :=
    Subgroup.map_sup _ _ _
  have movR : image r H = H := by
    change image r (_ ⊔ _) = _
    rw [mapSup,
      (image_part h N).1, (image_part h (image s N)).1]
  have movS : image s H = H := by
    change image s (_ ⊔ _) = _
    rw [mapSup,
      (image_part h N).2, (image_part h (image s N)).2, (factorFrame h).square, sup_comm]
  apply (hs H norm (pointwise_mem movR.le) (pointwise_mem movS.le)).resolve_left
  intro he
  apply hn.nonzero
  exact le_bot_iff.mp (((le_part (r := r) (N := N) (Or.inl rfl)).trans
    (le_sup_left : part r N ≤ H)).trans he.le)

private theorem minimal_cycle {r : MulAut B} {N M : Subgroup B} (hN : MinimalNormal N)
    (hM : M ∈ cycle (image r) N) : MinimalNormal M := by
  rcases hM with rfl | rfl | he
  · exact hN
  · exact hN.image r
  · exact Set.mem_singleton_iff.mp he ▸ (hN.image r).image r

/-- Every minimal normal factor is ordinarily simple. The remaining factors in its
frame orbit centralize it, so a subgroup normal in the factor is normal in the whole group. -/
theorem simple_factor {r s : MulAut B} (h : AutomorphismTriality r s) (hs : FrameSimple r s)
    {N : Subgroup B} (hn : MinimalNormal N) : IsSimpleGroup N := by
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hn.nonzero
  constructor
  intro U hU
  let P := U.map N.subtype
  have hPN : P ≤ N := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have normN : N ≤ normalizer (P : Set B) := by
    have e := le_normalizer_map (H := U) N.subtype
    rwa [normalizer_eq_top_iff.mpr hU,Subgroup.map_top,range_subtype] at e
  have mnorm {M : Subgroup B} (hm : MinimalNormal M) : M ≤ normalizer (P : Set B) := by
    by_cases he : M = N
    · exact he ▸ normN
    · exact (hm.commutes hn he).trans ((centralizer_le hPN).trans (centralizer_le_normalizer _))
  have pnorm : P.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← total h hs hn]
    exact sup_le (part_le.mpr fun _ hm => mnorm (minimal_cycle hn hm))
      (part_le.mpr fun _ hm => mnorm (minimal_cycle (hn.image s) hm))
  rcases hn.minimal P pnorm hPN with e | e
  · left
    apply map_subtype_inj.mp
    rwa [Subgroup.map_bot]
  · right
    apply map_subtype_inj.mp
    rwa [Subgroup.map_top,range_subtype]

/-- The minimal factor is nonabelian if the S-simple group is nonabelian. -/
theorem nonabelian_factor {r s : MulAut B} (h : AutomorphismTriality r s) (hs : FrameSimple r s)
    (ha : ¬ IsMulCommutative B) {N : Subgroup B} (hn : MinimalNormal N) : ¬ IsMulCommutative N := by
  intro hab
  have mcent {M : Subgroup B} (hm : MinimalNormal M) : M ≤ centralizer (N : Set B) := by
    by_cases he : M = N
    · subst M; exact le_centralizer_iff_isMulCommutative.mpr hab
    · exact hm.commutes hn he
  have htop : (⊤ : Subgroup B) ≤ centralizer (N : Set B) := by
    rw [← total h hs hn]
    exact sup_le (part_le.mpr fun _ hm => mcent (minimal_cycle hn hm))
      (part_le.mpr fun _ hm => mcent (minimal_cycle (hn.image s) hm))
  apply hn.nonzero
  apply le_bot_iff.mp
  rw [← center_eq_bot hs ha]
  intro x hx
  apply mem_center_iff.mpr
  intro y
  exact ((mem_centralizer_iff.mp (htop (mem_top y))) x hx).symm

private theorem perfect_sup {N M : Subgroup B} (hn : Group.IsPerfect N) (hm : Group.IsPerfect M) :
    Group.IsPerfect (N ⊔ M : Subgroup B) := by
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm (commutator_le_of_le le_rfl le_rfl)
  exact sup_le ((Subgroup.isPerfect_iff.mp hn).ge.trans (commutator_mono le_sup_left le_sup_left))
    ((Subgroup.isPerfect_iff.mp hm).ge.trans (commutator_mono le_sup_right le_sup_right))

private theorem part_perfect {r : MulAut B} {N : Subgroup B} [Group.IsPerfect N] :
    Group.IsPerfect (part r N) := by
  have h1 : Group.IsPerfect (image r N) := Group.IsPerfect.map _
  exact perfect_sup (perfect_sup inferInstance h1) (Group.IsPerfect.map _)

private theorem part_normal {r : MulAut B} {N : Subgroup B} (hn : MinimalNormal N) :
    (part r N).Normal := by
  have := hn.normal
  have := (hn.image r).normal
  have := ((hn.image r).image r).normal
  unfold part
  infer_instance

theorem reflected_in_cycle [Finite B] {r s : MulAut B} (h : AutomorphismTriality r s)
    (hs : FrameSimple r s) (ha : ¬ IsMulCommutative B) {N : Subgroup B} (hn : MinimalNormal N) :
    image s N ∈ cycle (image r) N := by
  classical
  by_contra dis
  let H := part r N
  let J := part r (image s N)
  have htotal : H ⊔ J = ⊤ := total h hs hn
  have commute : H ≤ centralizer (J : Set B) := by
    apply part_le.mpr
    intro M hm
    apply le_centralizer_iff.mp
    apply part_le.mpr
    intro A hA
    apply (minimal_cycle (hn.image s) hA).commutes (minimal_cycle hn hm)
    intro he
    have d := factorFrame h
    have eqc := (d.same_cycle hA).symm.trans ((congrArg (cycle (image r)) he).trans (d.same_cycle hm))
    exact dis (eqc ▸ (Or.inl rfl : image s N ∈ cycle (image r) (image s N)))
  have zB := center_eq_bot hs ha
  have central {x : B} (hx : x ∈ H) (hc : ∀ y ∈ H, y * x = x * y) : x = 1 := by
    have top : (⊤ : Subgroup B) ≤ centralizer {x} := by
      rw [← htotal]
      apply sup_le
      · exact fun y hy => mem_centralizer_singleton_iff.mpr (hc y hy)
      · exact fun y hy => mem_centralizer_singleton_iff.mpr ((mem_centralizer_iff.mp (commute hx)) y hy)
    have hz : x ∈ center B := mem_center_iff.mpr fun y => mem_centralizer_singleton_iff.mp (top (mem_top y))
    rwa [zB] at hz
  have zH : center H = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Subtype.ext (central x.property fun y hy => congrArg Subtype.val (mem_center_iff.mp hx ⟨y,hy⟩))
  have disjoint (x : B) (hx : x ∈ H) (hy : x ∈ J) : x = 1 :=
    central hx fun y hy' => ((mem_centralizer_iff.mp (commute hy')) x hy).symm
  have hRs : image r H = H := (image_part h N).1
  have hRJ : image r J = J := (image_part h (image s N)).1
  have hSJ : image s H = J := (image_part h N).2
  let a := (r.subgroupMap H).trans (MulEquiv.subgroupCongr hRs)
  have a_apply (x : H) : (a x : B) = r x := rfl
  have := part_normal (r := r) (hn.image s)
  let q := QuotientGroup.mk' J
  have split (x : H) : x * a x * a (a x) = 1 := by
    apply Subtype.ext
    apply disjoint _ ((x * a x * a (a x)).property)
    apply (QuotientGroup.eq_one_iff _).mp
    have sx : s x.val ∈ J := hSJ ▸ mem_map_of_mem s.toMonoidHom x.property
    have rx := pointwise_mem hRJ.le
    have kill (y : B) (hy : y ∈ J) : q y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    have eq := congrArg q (h.norm (x.val⁻¹))
    simp only [inv_inv,map_inv,map_mul,kill _ sx,kill _ (rx _ sx),kill _ (rx _ (rx _ sx)),
      inv_one,mul_one,map_one] at eq
    change q (x.val * (a x).val * (a (a x)).val) = 1
    simpa only [a_apply,map_mul] using eq
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr fun e =>
    hn.nonzero (le_bot_iff.mp ((le_part (r := r) (N := N) (Or.inl rfl)).trans e.le))
  have := simple_factor h hs hn
  have hperf : Group.IsPerfect N := ⟨(IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator N)).resolve_left
    (fun e => nonabelian_factor h hs ha hn ((commutator_eq_bot_iff N).mp e))⟩
  have : Group.IsPerfect H := part_perfect
  exact false_of_splitting_perfect zH a split

end Doro.TrialityFactors
