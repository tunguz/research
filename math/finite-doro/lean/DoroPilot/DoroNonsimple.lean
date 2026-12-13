import DoroPilot.TrialityFactors

/-!
# Doro's structural reduction for finite nonabelian S-simple groups

The finite case of Doro's dichotomy (Nagy–Vojtěchovský, Proposition 6.3). The triality norm
fixes the reflection-stable factor pointwise and the resulting group isomorphism intertwines
the specified rotation and reflection.
-/

namespace Doro.TrialityFactors
open Subgroup
universe u
variable {B : Type u} [Group B]

private theorem flip_apply {r s : MulAut B} (h : AutomorphismTriality r s) (x : B) :
    s (r x) = r (r (s x)) := by
  have e := congrArg s (h.dihedral x)
  rw [h.square] at e
  have w := congrArg (fun z => r (r z)) e
  simpa only [h.cube] using w

/-- A reflection-stable factor in a three-factor orbit gives the coordinate model, with
the reflection swapping the first and second coordinates. -/
theorem coordinate_of_fixed_factor {r s : MulAut B} (h : AutomorphismTriality r s)
    (hs : FrameSimple r s) (ha : ¬ IsMulCommutative B) {N : Subgroup B} (hn : MinimalNormal N)
    (fixed : image s N = N) (moved : image r N ≠ N) (htop : part r N = ⊤) :
    ∃ e : B ≃* CoordinateTriple.Triple N,
      (∀ x, e (r x) = CoordinateTriple.rotate N (e x)) ∧
      (∀ x, e (s x) = CoordinateTriple.swap N (e x)) := by
  classical
  have d := factorFrame h
  have e20 : image r (image r N) ≠ N := by
    intro e
    exact moved ((congrArg (image r) e).symm.trans (d.cube N))
  have e21 : image r (image r N) ≠ image r N := by
    intro e
    exact moved ((e.symm.trans ((congrArg (image r) e).symm)).trans (d.cube N))
  have hN1 := hn.image r
  have hN2 := hN1.image r
  have mem1 (x : N) : r (x : B) ∈ image r N := mem_map_of_mem _ x.property
  have mem2 (x : N) : r (r (x : B)) ∈ image r (image r N) := mem_map_of_mem _ (mem1 x)
  have c01 (x y : N) : Commute (x : B) (r (y : B)) :=
    mem_centralizer_iff.mp ((hN1.commutes hn moved) (mem1 y)) _ x.property
  have c02 (x y : N) : Commute (x : B) (r (r (y : B))) :=
    mem_centralizer_iff.mp ((hN2.commutes hn e20) (mem2 y)) _ x.property
  have c12 (x y : N) : Commute (r (x : B)) (r (r (y : B))) :=
    mem_centralizer_iff.mp ((hN2.commutes hN1 e21) (mem2 y)) _ (mem1 x)
  have simpN := simple_factor h hs hn
  have zN : center N = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center N)).resolve_right
    (fun e => nonabelian_factor h hs ha hn (center_eq_top_iff.mp e))
  have center_test (z : N) (hz : ∀ x : N, Commute (x : B) (z : B)) : z = 1 := by
    have ht : z ∈ center N := mem_center_iff.mpr fun x => Subtype.ext (hz x).eq
    rwa [zN] at ht
  have pointwise (x : N) : s (x : B) = x := by
    let m : N := ⟨x.val⁻¹ * s x.val, N.mul_mem (N.inv_mem x.property)
      (pointwise_mem fixed.le _ x.property)⟩
    have norm : m.val * r m.val * r (r m.val) = 1 := h.norm x
    have eq : m.val = (r m.val * r (r m.val))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rwa [← mul_assoc]
    have hm := center_test m fun y => by
      rw [eq]; exact ((c01 y m).mul_right (c02 y m)).inv_right
    exact (inv_mul_eq_one.mp (congrArg Subtype.val hm)).symm
  let f1 := r.toMonoidHom.comp N.subtype
  let f2 := r.toMonoidHom.comp f1
  let f20 := f2.noncommCoprod N.subtype fun x y => (c02 y x).symm
  let f : CoordinateTriple.Triple N →* B := f1.noncommCoprod f20 fun x yz =>
    (c12 x yz.1).mul_right (c01 yz.2 x).symm
  have formula (x y z : N) : f (x,y,z) = r x.val * (r (r y.val) * z.val) := rfl
  have rotate (v : CoordinateTriple.Triple N) : f (CoordinateTriple.rotate N v) = r (f v) := by
    obtain ⟨x,y,z⟩ := v
    change r z.val * (r (r x.val) * y.val) = r (r x.val * (r (r y.val) * z.val))
    simp only [map_mul,h.cube]
    simpa only [mul_assoc] using ((c12 z x).mul_right (c01 y z).symm).eq
  have reflect (v : CoordinateTriple.Triple N) : f (CoordinateTriple.swap N v) = s (f v) := by
    obtain ⟨x,y,z⟩ := v
    change r y.val * (r (r x.val) * z.val) = s (r x.val * (r (r y.val) * z.val))
    simp only [map_mul,flip_apply h,h.cube,pointwise]
    rw [← mul_assoc, (c12 y x).eq, mul_assoc]
  have last (v : CoordinateTriple.Triple N) (he : f v = 1) : v.2.2 = 1 := by
    obtain ⟨x,y,z⟩ := v
    rw [formula,← mul_assoc] at he
    have ez : z.val = (r x.val * r (r y.val))⁻¹ := eq_inv_of_mul_eq_one_right he
    apply center_test
    intro u
    change Commute (u : B) z.val
    rw [ez]
    exact ((c01 u x).mul_right (c02 u y)).inv_right
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro v hv
    have hw := last v hv
    have rv : f (CoordinateTriple.rotate N v) = 1 := by rw [rotate,hv,map_one]
    have y := last _ rv
    have rv2 : f (CoordinateTriple.rotate N (CoordinateTriple.rotate N v)) = 1 := by
      rw [rotate,rv,map_one]
    exact Prod.ext (last _ rv2) (Prod.ext y hw)
  have sur : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← htop]
    unfold part
    apply sup_le (sup_le ?_ ?_) ?_
    · intro z hz
      exact ⟨(1,1,⟨z,hz⟩),by simp [formula]⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨(⟨x,hx⟩,1,1),by simp [formula]⟩
    · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨(1,⟨y,hy⟩,1),by simp [formula]⟩
  let e := MulEquiv.ofBijective f ⟨inj,sur⟩
  refine ⟨e.symm,?_,?_⟩
  · intro x
    apply e.injective
    change e (e.symm (r x)) = f (CoordinateTriple.rotate N (e.symm x))
    rw [e.apply_symm_apply, rotate, show f (e.symm x) = x from e.apply_symm_apply x]
  · intro x
    apply e.injective
    change e (e.symm (s x)) = f (CoordinateTriple.swap N (e.symm x))
    rw [e.apply_symm_apply, reflect, show f (e.symm x) = x from e.apply_symm_apply x]

/-- A finite nonabelian S-simple group with triality is ordinarily simple or a coordinate
triple of an ordinary nonabelian simple group, with the frame acting as specified. -/
theorem simple_or_coordinate [Finite B] {r s : MulAut B} (h : AutomorphismTriality r s)
    (hs : FrameSimple r s) (ha : ¬ IsMulCommutative B) :
    IsSimpleGroup B ∨ ∃ (T : Type u) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
      ¬ IsMulCommutative T ∧ ∃ e : B ≃* CoordinateTriple.Triple T,
        (∀ x, e (r x) = CoordinateTriple.rotate T (e x)) ∧
        (∀ x, e (s x) = CoordinateTriple.swap T (e x)) := by
  classical
  have : Nontrivial B := not_subsingleton_iff_nontrivial.mp (fun hsub =>
    ha (isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _))
  obtain ⟨N, hn⟩ := exists_minimalNormal (B := B)
  have movedIn := reflected_in_cycle h hs ha hn
  have whole : part r N = ⊤ := by
    have ht := total h hs hn
    rwa [part_congr h movedIn,sup_idem] at ht
  obtain ⟨C,hC,hfix⟩ := (factorFrame h).fixed_factor movedIn
  have hCmin : MinimalNormal C := by
    rcases hC with rfl | rfl | he
    · exact hn
    · exact hn.image r
    · exact Set.mem_singleton_iff.mp he ▸ (hn.image r).image r
  have hcTop := (part_congr h hC).trans whole
  have hsimple := simple_factor h hs hCmin
  by_cases same : image r C = C
  · left
    have eq : C = ⊤ := by simpa [part,same] using hcTop
    subst C
    exact (Subgroup.topEquiv.isSimpleGroup_congr).mp hsimple
  · right
    exact ⟨C,inferInstance,inferInstance,hsimple,nonabelian_factor h hs ha hCmin,
      coordinate_of_fixed_factor h hs ha hCmin hfix same hcTop⟩

end Doro.TrialityFactors
