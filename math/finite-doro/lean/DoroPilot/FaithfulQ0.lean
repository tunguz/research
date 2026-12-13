import DoroPilot.SimpleMark
import DoroPilot.ThreeFramesCore

/-!
# The faithful form of the zero-3-core theorem

The kernel condition in `Q0` says that every normal, triality-stable subgroup acting as
a 3-group acts trivially. On the faithful image this kills the characteristic subgroup
`O₃(G)`. The ambient group need not have been finite: its image on the finite module is.
-/

namespace Doro

/-- The largest normal p-subgroup, defined as the supremum of all normal p-subgroups. -/
def primeCore (p : ℕ) (H : Type*) [Group H] : Subgroup H :=
  sSup {P : Subgroup H | P.Normal ∧ IsPGroup p P}

theorem le_primeCore {H : Type*} [Group H] {p : ℕ} {P : Subgroup H}
    (hn : P.Normal) (hp : IsPGroup p P) : P ≤ primeCore p H :=
  le_sSup (show P ∈ {K : Subgroup H | K.Normal ∧ IsPGroup p K} from ⟨hn, hp⟩)

theorem isPGroup_primeCore (p : ℕ) (H : Type*) [Group H] : IsPGroup p (primeCore p H) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

instance primeCore_characteristic (p : ℕ) (H : Type*) [Group H] :
    (primeCore p H).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro φ
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sSup_le
  intro K hK
  apply Subgroup.map_le_iff_le_comap.mp
  exact le_primeCore (hK.1.map φ.toMonoidHom φ.surjective) (hK.2.map φ.toMonoidHom)

/-- A characteristic subgroup of an embedded group is stable under the right conjugation
by each ambient element normalizing that group. -/
theorem characteristic_rc_mem {𝔾 : Type*} [Group 𝔾] {G : Subgroup 𝔾} {K : Subgroup G}
    [K.Characteristic] {s : 𝔾} (hs : s ∈ Subgroup.normalizer (G : Set 𝔾)) {x : 𝔾}
    (hx : x ∈ K.map G.subtype) : rc x s ∈ K.map G.subtype := by
  obtain ⟨k, hk, rfl⟩ := hx
  let t : Subgroup.normalizer (G : Set 𝔾) := ⟨s, hs⟩
  let φ := G.normalizerMonoidHom t⁻¹
  refine ⟨φ k, Subgroup.characteristic_iff_le_comap.mp inferInstance φ hk, ?_⟩
  change s⁻¹ * (k : 𝔾) * (s⁻¹)⁻¹ = rc (k : 𝔾) s
  simp [rc]

/-- The commutator subgroup with the triality frame maps into its counterpart in any image. -/
theorem map_commS_le {𝔾 ℍ : Type*} [Group 𝔾] [Group ℍ] (q : 𝔾 →* ℍ)
    (F : S3Frame 𝔾) (G : Subgroup 𝔾) : (commS F G).map q ≤ commS (F.map q) (G.map q) := by
  apply Subgroup.map_le_iff_le_comap.mpr
  rw [commS, Subgroup.closure_le]
  rintro _ ⟨g, hg, s, hs, rfl⟩
  apply Subgroup.subset_closure
  refine ⟨q g, ⟨g, hg, rfl⟩, q s, ?_, ?_⟩
  · simp only [S3elts, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S3Frame.map]
  · simp only [map_mul, map_inv, map_rc]

/-- The faithful zero-core implication for one fixed action. -/
def FaithfulZeroCoreCase {𝔾 V : Type*} [Group 𝔾] [AddCommGroup V]
    (R : RightRep 𝔾 V) (F : S3Frame 𝔾) (G : Subgroup 𝔾) : Prop :=
    IsTriality F G → G ≤ commS F G → Char3 V → Admissible R F G →
    ∀ v : V, v ≠ 0 → R.act F.ρ v = v → R.act F.σ v = -v →
    AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤ →
    (∀ g ∈ G, (∀ x, R.act g x = x) → g = 1) →
    primeCore 3 G = ⊥ → G = ⊥

/-- The manuscript's faithful statement of Theorem 3.4, in a finite ambient group. -/
def FaithfulQ0 : Prop :=
  ∀ (𝔾 V : Type) [Group 𝔾] [Finite 𝔾] [AddCommGroup V] [Finite V]
    (R : RightRep 𝔾 V) (F : S3Frame 𝔾) (G : Subgroup 𝔾), FaithfulZeroCoreCase R F G

/-- The kernel-form implication for one fixed action, with the hypotheses used in `Q0`. -/
def KernelZeroCoreCase {𝔾 V : Type*} [Group 𝔾] [AddCommGroup V]
    (R : RightRep 𝔾 V) (F : S3Frame 𝔾) (G : Subgroup 𝔾) : Prop :=
  IsTriality F G → G ≤ commS F G → Char3 V → Admissible R F G →
  ∀ v : V, v ≠ 0 → R.act F.ρ v = v → R.act F.σ v = -v →
  AddSubgroup.closure (Set.range fun g : G => R.act g v) = ⊤ →
  (∀ P : Subgroup 𝔾, P ≤ G → (∀ g ∈ G, ∀ p ∈ P, rc p g ∈ P) →
    (∀ p ∈ P, rc p F.ρ ∈ P) → (∀ p ∈ P, rc p F.σ ∈ P) →
    (∀ p ∈ P, ∃ n : ℕ, ∀ x, R.act (p ^ (3 ^ n)) x = x) →
    ∀ p ∈ P, ∀ x, R.act p x = x) →
  ∀ g ∈ G, ∀ x, R.act g x = x

/-- A group element lies in the permutation kernel precisely when its right action is
the identity. The inverse in the definition of `toPerm` gives the same kernel. -/
theorem RightRep.mem_toPerm_ker_iff {𝔾 V : Type*} [Group 𝔾] [AddCommGroup V]
    (R : RightRep 𝔾 V) (g : 𝔾) : g ∈ R.toPerm.ker ↔ ∀ x, R.act g x = x := by
  change R.toPerm g = 1 ↔ _
  constructor
  · intro h x
    have he := Equiv.congr_fun h (R.act g x)
    change R.act g⁻¹ (R.act g x) = R.act g x at he
    exact he.symm.trans (R.act_inv_act g x)
  · intro h
    ext x
    change R.act g⁻¹ x = x
    rw [← h x, R.act_inv_act, h]

/-- Passage to the actual faithful image, including the preimage of its 3-core. An
injection into the permutation image transports properties of that image to the new
acting group. Only the module needs to be finite. -/
theorem kernelZeroCore_of_faithfulImage {𝔾 V : Type} [Group 𝔾] [AddCommGroup V] [Finite V]
    (R : RightRep 𝔾 V) (F : S3Frame 𝔾) (G : Subgroup 𝔾)
    (faithful : ∀ (A : Type) [Group A] [Finite A] (R' : RightRep A V)
      (F' : S3Frame A) (H : Subgroup A) (i : H →* G.map R.toPerm),
      Function.Injective i → FaithfulZeroCoreCase R' F' H) : KernelZeroCoreCase R F G := by
  intro hG hGS h3 hadm v hv hρ hσ hcyc hkernel
  let K := R.toPerm.ker
  let q := QuotientGroup.mk' K
  let H := G.map q
  have kerAct : ∀ k ∈ K, ∀ x, R.act k x = x := fun k hk => (R.mem_toPerm_ker_iff k).mp hk
  let R' := R.descend K kerAct
  have actq (g : 𝔾) (x : V) : R'.act (q g) x = R.act g x := rfl
  have q_one (g : 𝔾) : q g = 1 ↔ ∀ x, R.act g x = x :=
    (QuotientGroup.eq_one_iff _).trans (R.mem_toPerm_ker_iff g)
  let : Finite (𝔾 ⧸ K) := Finite.of_injective (QuotientGroup.quotientKerEquivRange R.toPerm)
    (QuotientGroup.quotientKerEquivRange R.toPerm).injective
  have hH : IsTriality (F.map q) H := hG.map q
  have hHρ : (F.map q).ρ ∈ nrm H := mem_nrm_of hH.conj_ρ fun h hh => by
    rw [(F.map q).ρ_inv, ← rc_rc]
    exact hH.conj_ρ _ (hH.conj_ρ h hh)
  have hHσ : (F.map q).σ ∈ nrm H := mem_nrm_of hH.conj_σ fun h hh => by
    rw [(F.map q).σ_inv]
    exact hH.conj_σ h hh
  let C := (primeCore 3 H).map H.subtype
  let P := G ⊓ C.comap q
  have killP : ∀ p ∈ P, ∀ x, R.act p x = x := by
    apply hkernel P inf_le_left
    · intro g hg p hp
      refine ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) hp.1) hg, ?_⟩
      change q (rc p g) ∈ C
      rw [map_rc]
      exact characteristic_rc_mem
        (Subgroup.le_normalizer (show q g ∈ H from ⟨g,hg,rfl⟩)) hp.2
    · intro p hp
      refine ⟨hG.conj_ρ p hp.1, ?_⟩
      change q (rc p F.ρ) ∈ C
      rw [map_rc]
      exact characteristic_rc_mem hHρ hp.2
    · intro p hp
      refine ⟨hG.conj_σ p hp.1, ?_⟩
      change q (rc p F.σ) ∈ C
      rw [map_rc]
      exact characteristic_rc_mem hHσ hp.2
    · intro p hp
      have hp' := ((isPGroup_primeCore 3 H).map H.subtype) (⟨q p, hp.2⟩ : C)
      obtain ⟨n, hn⟩ := hp'
      refine ⟨n, (q_one _).mp ?_⟩
      rw [map_pow]
      exact congrArg Subtype.val hn
  have zeroCore : primeCore 3 H = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨g, hg, he⟩ := x.property
    have hp : g ∈ P := ⟨hg, ⟨x, hx, he.symm⟩⟩
    exact Subgroup.mem_bot.mpr (Subtype.ext (he.symm.trans ((q_one g).mpr (killP g hp))))
  have hcyc' : AddSubgroup.closure (Set.range fun g : H => R'.act g v) = ⊤ := by
    apply top_unique
    rw [← hcyc]
    apply AddSubgroup.closure_mono
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨q g, g, g.2, rfl⟩, actq g v⟩
  let lift := QuotientGroup.kerLift R.toPerm
  let i : H →* G.map R.toPerm := (lift.comp H.subtype).codRestrict _ (fun h => by
    obtain ⟨g,hg,he⟩ := h.property
    exact ⟨g,hg,congrArg lift he⟩)
  have hi : Function.Injective i := fun x y he => Subtype.ext
    (QuotientGroup.kerLift_injective R.toPerm (congrArg Subtype.val he))
  have hHbot : H = ⊥ := faithful _ R' (F.map q) H i hi hH
    ((Subgroup.map_mono hGS).trans (map_commS_le q F G)) h3
    (admissible_descend R K kerAct F G hG hadm) v hv hρ hσ hcyc'
    (by rintro _ ⟨g, _, rfl⟩ h; exact (q_one _).mpr h) zeroCore
  intro g hg
  apply (q_one g).mp
  have mem : q g ∈ H := ⟨g, hg, rfl⟩
  simpa [hHbot] using mem

/-- The faithful statement of Theorem 3.4 supplies the kernel statement for every action. -/
theorem q0_of_faithfulQ0 (faithful : FaithfulQ0) : Q0 := by
  intro 𝔾 V _ _ _ R F G _
  exact kernelZeroCore_of_faithfulImage R F G fun A _ _ R' F' H _ _ =>
    faithful A V R' F' H

/-- Under a faithful action, the kernel hypothesis of `Q0` follows from the vanishing of
the ordinary normal 3-core. -/
theorem faithfulQ0_of_q0 (qzero : Q0) : FaithfulQ0 := by
  intro 𝔾 V _ _ _ _ R F G hG hGS h3 hadm v hv hρ hσ hcyc faith core
  have trivial := qzero 𝔾 V R F G (Set.toFinite _) hG hGS h3 hadm v hv hρ hσ hcyc
  apply le_antisymm _ bot_le
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply faith g hg
  apply trivial _ g hg
  intro P hPG hPn _ _ hP p hp x
  let N := P.subgroupOf G
  have normal : N.Normal := ⟨fun a ha b => by
    change (b : 𝔾) * (a : 𝔾) * (b : 𝔾)⁻¹ ∈ P
    simpa only [rc, inv_inv] using hPn (b : 𝔾)⁻¹ (G.inv_mem b.2) a ha⟩
  have three : IsPGroup 3 N := by
    rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := hP a ha
    exact ⟨n, Subtype.ext (Subtype.ext (faith _ (G.pow_mem a.2 _) hn))⟩
  have h := le_primeCore normal three (show (⟨p, hPG hp⟩ : G) ∈ N from hp)
  rw [core, Subgroup.mem_bot] at h
  have he : p = 1 := congrArg Subtype.val h
  rw [he, R.act_one]

/-- The two formulations of Theorem 3.4 are equivalent. -/
theorem faithfulQ0_iff_q0 : FaithfulQ0 ↔ Q0 := ⟨q0_of_faithfulQ0, faithfulQ0_of_q0⟩

end Doro
