import DoroPilot.ConjugatePairs

/-!
# Relative multiplication groups of Moufang subloops

Lift the translations of an embedded loop to autotopisms of the ambient loop while recording
their three restrictions to the smaller loop. The kernel of restriction acts diagonally by
automorphisms fixing the smaller loop pointwise, and centralizes the lifted translations.

The relative multiplication result used in Lemma 5.1 is due to Drápal (J. Algebra 635,
2023), also proved in Drápal–Vojtěchovský, *Congruence solvability in finite Moufang loops
of order coprime to three* (authors’ manuscript, Theorem 5.5). Here the hypothesis is on
the intrinsic multiplication group. The paired-autotopism argument proves this form directly.
-/

namespace Doro

theorem isPGroup_closure_of_nilpotent {G : Type*} [Group G] [Finite G]
    (s : Set G) [Group.IsNilpotent (Subgroup.closure s)]
    (h : ∀ x ∈ s, ∃ n : ℕ, x ^ (3 ^ n) = 1) : IsPGroup 3 (Subgroup.closure s) := by
  let A := Subgroup.closure s
  let P : Sylow 3 A := Classical.arbitrary _
  let _ := Sylow.unique_of_normal P (by infer_instance)
  have hle : A ≤ P.toSubgroup.map A.subtype := by
    change Subgroup.closure s ≤ _
    rw [Subgroup.closure_le]
    intro g hg
    let a : A := ⟨g, Subgroup.subset_closure hg⟩
    obtain ⟨n, hn⟩ := h g hg
    have ha : a ^ (3 ^ n) = 1 := Subtype.ext hn
    have hp : IsPGroup 3 (Subgroup.zpowers a) :=
      IsPGroup.of_card_dvd_pow ((Nat.card_zpowers a).symm ▸ orderOf_dvd_iff_pow_eq_one.mpr ha)
    obtain ⟨P', hP'⟩ := hp.exists_le_sylow
    have heq : P' = P := Subsingleton.elim _ _
    exact ⟨a, heq ▸ hP' (Subgroup.mem_zpowers a), rfl⟩
  exact (P.isPGroup.map A.subtype).to_le hle

private theorem isPGroup_prod_three {G H : Type*} [Group G] [Group H]
    (hG : IsPGroup 3 G) (hH : IsPGroup 3 H) : IsPGroup 3 (G × H) := by
  rw [isPGroup_iff_pow_pow_eq_one]
  rintro ⟨x, y⟩
  obtain ⟨n, hn⟩ := hG.exists_pow_pow_eq_one x
  obtain ⟨m, hm⟩ := hH.exists_pow_pow_eq_one y
  refine ⟨n + m, Prod.ext ?_ ?_⟩
  · change x ^ (3 ^ (n + m)) = 1
    rw [pow_add, pow_mul, hn, one_pow]
  · change y ^ (3 ^ (n + m)) = 1
    rw [Nat.add_comm, pow_add, pow_mul, hm, one_pow]

namespace RelativeThree

noncomputable section

variable {Q L : Type*} [MoufangLoop Q] [MoufangLoop L]
variable (i : Q → L)

private abbrev Small (Q : Type*) [MoufangLoop Q] := mlt Q × mlt Q × mlt Q
private abbrev Both (Q L : Type*) [MoufangLoop Q] [MoufangLoop L] := Autotopism L × Small Q

private noncomputable def genL (x : Q) : Both Q L :=
  (autoL (i x), mltLeft x * mltRight x, (mltLeft x)⁻¹, mltLeft x)

private noncomputable def genR (x : Q) : Both Q L :=
  (autoR (i x), (mltRight x)⁻¹, mltLeft x * mltRight x, mltRight x)

private def gens : Set (Both Q L) := Set.range (genL i) ∪ Set.range (genR i)

private abbrev A := Subgroup.closure (gens i)

private def agrees (u : Equiv.Perm L) (v : mlt Q) := ∀ x : Q, u (i x) = i (v.val x)

omit [MoufangLoop L] in
private theorem agrees_mul {u u' : Equiv.Perm L} {v v' : mlt Q}
    (h : agrees i u v) (h' : agrees i u' v') : agrees i (u * u') (v * v') :=
  fun x => (congrArg u (h' x)).trans (h (v'.val x))

omit [MoufangLoop L] in
private theorem agrees_inv {u : Equiv.Perm L} {v : mlt Q} (h : agrees i u v) :
    agrees i u⁻¹ v⁻¹ := by
  intro x
  apply u.injective
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Subgroup.coe_inv] using
    (h (v⁻¹.val x)).symm

private def compatible (d : Both Q L) : Prop :=
  agrees i d.1.val.1 d.2.1 ∧ agrees i d.1.val.2.1 d.2.2.1 ∧ agrees i d.1.val.2.2 d.2.2.2

private theorem compatible_of_mem (hm : ∀ x y, i (x * y) = i x * i y) {d : Both Q L}
    (hd : d ∈ A i) : compatible i d := by
  have left (x : Q) : agrees i (Lperm (i x)) (mltLeft x) := fun y => (hm x y).symm
  have right (x : Q) : agrees i (Rperm (i x)) (mltRight x) := fun y => (hm y x).symm
  induction hd using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨agrees_mul i (left q) (right q), agrees_inv i (left q), left q⟩
    · exact ⟨agrees_inv i (right q), agrees_mul i (left q) (right q), right q⟩
  | one => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | mul a b _ _ ha hb =>
    exact ⟨agrees_mul i ha.1 hb.1, agrees_mul i ha.2.1 hb.2.1, agrees_mul i ha.2.2 hb.2.2⟩
  | inv a _ ha => exact ⟨agrees_inv i ha.1, agrees_inv i ha.2.1, agrees_inv i ha.2.2⟩

private def restriction : A i →* Small Q := (MonoidHom.snd _ _).comp (A i).subtype

private theorem fixes_iff_diagonal {t : Autotopism L} (ha : t.val.1 1 = 1)
    (hb : t.val.2.1 1 = 1) :
    t.val.1 = t.val.2.2 ∧ t.val.2.1 = t.val.2.2 ∧
      ∀ x y, t.val.2.2 (x * y) = t.val.2.2 x * t.val.2.2 y := by
  have h1 : t.val.1 = t.val.2.2 := Equiv.Perm.ext fun x => by
    simpa only [hb, Loop.mul_one] using t.property x 1
  have h2 : t.val.2.1 = t.val.2.2 := Equiv.Perm.ext fun x => by
    simpa only [ha, Loop.one_mul] using t.property 1 x
  exact ⟨h1, h2, fun x y => by simpa only [h1, h2] using (t.property x y).symm⟩

private theorem ker_central (h1 : i 1 = 1) (hm : ∀ x y, i (x * y) = i x * i y) :
    (restriction i).ker ≤ Subgroup.center (A i) := by
  intro k hk
  have hk1 : k.val.2 = 1 := hk
  obtain ⟨hα, hβ, hγ⟩ := compatible_of_mem i hm k.property
  have fa (x : Q) : k.val.1.val.1 (i x) = i x := by simpa [hk1] using hα x
  have fb (x : Q) : k.val.1.val.2.1 (i x) = i x := by simpa [hk1] using hβ x
  have fc (x : Q) : k.val.1.val.2.2 (i x) = i x := by simpa [hk1] using hγ x
  obtain ⟨hα', hβ', hf⟩ := fixes_iff_diagonal
    (h1 ▸ fa 1) (h1 ▸ fb 1) (t := k.val.1)
  have hleft (q : Q) : Commute k.val.1.val.2.2 (Lperm (i q)) :=
    Equiv.Perm.ext fun x => (hf (i q) x).trans (by rw [fc]; rfl)
  have hright (q : Q) : Commute k.val.1.val.2.2 (Rperm (i q)) :=
    Equiv.Perm.ext fun x => (hf x (i q)).trans (by rw [fc]; rfl)
  have hg : ∀ z ∈ gens i, Commute k.val z := by
    rintro z (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · apply Prod.ext
      · apply Subtype.ext
        change (k.val.1.val.1 * Mperm (i q), k.val.1.val.2.1 * (Lperm (i q))⁻¹,
          k.val.1.val.2.2 * Lperm (i q)) =
          (Mperm (i q) * k.val.1.val.1, (Lperm (i q))⁻¹ * k.val.1.val.2.1,
            Lperm (i q) * k.val.1.val.2.2)
        rw [hα', hβ']
        exact Prod.ext ((hleft q).mul_right (hright q)).eq
          (Prod.ext (hleft q).inv_right.eq (hleft q).eq)
      · change k.val.2 * (genL i q).2 = (genL i q).2 * k.val.2
        rw [hk1, one_mul, mul_one]
    · apply Prod.ext
      · apply Subtype.ext
        change (k.val.1.val.1 * (Rperm (i q))⁻¹, k.val.1.val.2.1 * Mperm (i q),
          k.val.1.val.2.2 * Rperm (i q)) =
          ((Rperm (i q))⁻¹ * k.val.1.val.1, Mperm (i q) * k.val.1.val.2.1,
            Rperm (i q) * k.val.1.val.2.2)
        rw [hα', hβ']
        exact Prod.ext (hright q).inv_right.eq
          (Prod.ext ((hleft q).mul_right (hright q)).eq (hright q).eq)
      · change k.val.2 * (genR i q).2 = (genR i q).2 * k.val.2
        rw [hk1, one_mul, mul_one]
  rw [Subgroup.mem_center_iff]
  rintro ⟨g,hg⟩
  apply Subtype.ext
  have h : Commute k.val g := by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hg x hx
    | one => exact Commute.one_right _
    | mul a b _ _ ha hb => exact ha.mul_right hb
    | inv a _ ha => exact ha.inv_right
  exact h.eq.symm

omit [MoufangLoop L] in
private theorem agrees_pow {u : Equiv.Perm L} {v : mlt Q} (h : agrees i u v) (n : ℕ) :
    agrees i (u ^ n) (v ^ n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact agrees_mul i ih h

private theorem translate_powers {x : L} {n : ℕ} (hx : Lperm x ^ n = 1) :
    Rperm x ^ n = 1 ∧ Mperm x ^ n = 1 := by
  have hr : ((MulAut.conj (jperm : Equiv.Perm L)) (Lperm x)) ^ n = 1 := by
    rw [← map_pow, hx, map_one]
  rw [MulAut.conj_apply, jperm_inv, jperm_Lperm_jperm_inv, inv_pow, inv_eq_one] at hr
  refine ⟨hr, ?_⟩
  change (Lperm x * Rperm x) ^ n = 1
  have hc : Commute (Lperm x) (Rperm x) := Lperm_mul_Rperm_comm x
  rw [hc.mul_pow, hx, hr, one_mul]

private theorem gen_powers (h1 : i 1 = 1) (hm : ∀ x y, i (x * y) = i x * i y)
    (hp : IsPGroup 3 (mlt Q)) (q : Q) :
    ∃ k : ℕ, (genL i q) ^ (3 ^ k) = 1 ∧ (genR i q) ^ (3 ^ k) = 1 := by
  obtain ⟨k, hLq⟩ := hp.exists_pow_pow_eq_one (mltLeft q)
  let n := 3 ^ k
  have hq : Lperm q ^ n = 1 := congrArg Subtype.val hLq
  have hL : Lperm (i q) ^ n = 1 := by
    have agree : agrees i (Lperm (i q)) (mltLeft q) := fun y => (hm q y).symm
    have ha := agrees_pow i agree n 1
    have he : (Lperm (i q) ^ n) 1 = 1 := by
      simpa only [hLq, h1, Subgroup.coe_one, Equiv.Perm.one_apply, n] using ha
    rw [← Lperm_loopPow, loopPow, he, Lperm_one]
  obtain ⟨hR, hM⟩ := translate_powers hL
  obtain ⟨hrq, hmq⟩ := translate_powers hq
  have hRq : (mltRight q) ^ n = 1 := Subtype.ext hrq
  have hMq : (mltLeft q * mltRight q) ^ n = 1 := Subtype.ext hmq
  refine ⟨k, Prod.ext (Subtype.ext ?_) ?_, Prod.ext (Subtype.ext ?_) ?_⟩
  · change (Mperm (i q) ^ n, (Lperm (i q))⁻¹ ^ n, Lperm (i q) ^ n) = (1, 1, 1)
    rw [hM, inv_pow, hL, inv_one]
  · change ((mltLeft q * mltRight q) ^ n, (mltLeft q)⁻¹ ^ n, mltLeft q ^ n) = (1, 1, 1)
    rw [hMq, inv_pow, hLq, inv_one]
  · change ((Rperm (i q))⁻¹ ^ n, Mperm (i q) ^ n, Rperm (i q) ^ n) = (1, 1, 1)
    rw [inv_pow, hR, inv_one, hM]
  · change ((mltRight q)⁻¹ ^ n, (mltLeft q * mltRight q) ^ n, mltRight q ^ n) = (1, 1, 1)
    rw [inv_pow, hRq, inv_one, hMq]

/-- For a Moufang subloop whose intrinsic multiplication group is a 3-group, its relative
multiplication group in any finite ambient Moufang loop is also a 3-group. -/
theorem _root_.Doro.isPGroup_relativeMlt_of_mlt [Finite L] (hi : Function.Injective i)
    (h1 : i 1 = 1) (hm : ∀ x y, i (x * y) = i x * i y) (hp : IsPGroup 3 (mlt Q)) :
    IsPGroup 3 (relativeMlt (Set.range i)) := by
  let _ : Finite Q := Finite.of_injective i hi
  have hp' := isPGroup_prod_three hp (isPGroup_prod_three hp hp)
  have _ : Group.IsNilpotent (Small Q) := hp'.isNilpotent
  have _ : Group.IsNilpotent (A i) :=
    Subgroup.isNilpotent_of_ker_le_center (restriction i) (ker_central i h1 hm)
  have hA : IsPGroup 3 (A i) := by
    apply isPGroup_closure_of_nilpotent
    rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · obtain ⟨k, hk, _⟩ := gen_powers i h1 hm hp q
      exact ⟨k, hk⟩
    · obtain ⟨k, _, hk⟩ := gen_powers i h1 hm hp q
      exact ⟨k, hk⟩
  let f : Both Q L →* Equiv.Perm L := (thirdProj L).comp (MonoidHom.fst _ _)
  apply ((hA.map f).comap_subtype (K := mlt L)).to_le
  rw [relativeMlt, Subgroup.closure_le]
  rintro _ (⟨_, ⟨q, rfl⟩, rfl⟩ | ⟨_, ⟨q, rfl⟩, rfl⟩)
  · exact ⟨genL i q, Subgroup.subset_closure (Or.inl ⟨q, rfl⟩), rfl⟩
  · exact ⟨genR i q, Subgroup.subset_closure (Or.inr ⟨q, rfl⟩), rfl⟩

end

end RelativeThree

end Doro
