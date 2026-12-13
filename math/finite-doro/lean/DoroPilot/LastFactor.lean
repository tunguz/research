import DoroPilot.Degrees
import DoroPilot.Statement

/-!
# Section 6: the last lower-central factor, assuming Theorem 3.4 and Proposition 5.2

> *Proof of Theorem 1.1.*  Let `d` be the class of `N`, and choose a nonzero minimal combined
> submodule `V` of the actual subgroup `γ_d(N) = Λ_d`.  We have `V^Γ = 0` and `P_Γ(V) = 0` by
> Proposition 5.2.  Lemma 4.1 and `V^Γ = 0` give `E(V) = 0`.  As before, the ordinary
> restriction of `V` is semisimple, with one `S`-orbit of types.  The orbit cannot have size
> two or six, since a `ρ`-fixed vector on one `ρ`-orbit minus its `σ`-image would lie in
> `E(V)`.  In size three, the `σ`-stable component is pointwise positive by the orbit-sum
> argument.  It would give a nonzero ordinary submodule in `P_Γ(V)`.
>
> There is therefore a single ordinary type `W`.  Its support is `S`-invariant and has size at
> most one.  Since `S` acts transitively on the three coordinates, the support is empty.  The
> ordinary image `H` on `W` is abelian by `J' = D₀D₁D₂`.  A finite abelian group acting
> faithfully and irreducibly over `k` is cyclic of order prime to three, since its image
> algebra is a finite field, and its multiplicative group is cyclic.  The kernel on `W` is
> `S`-stable because its type is invariant.  Hence `H` inherits triality and `H = [H,S]`.  As
> `Aut(H)` is abelian, `ρ` acts trivially.  Triality now gives `(h⁻¹h^σ)³ = 1` for all
> `h ∈ H`, so `σ` acts trivially as well.  Thus `H = 1`.  Semisimplicity yields `V^Γ = V`,
> contradicting `V^Γ = 0`.  This rules out the proposed counterexample.

## The single type: the kernel assertion

The orbit analysis is the orbit assertion of Theorem 4.7, formalized as `orbit_three` for any
finite combined-simple module `U` of characteristic three with `E(U) = 0` on which `G` acts
nontrivially.  `orbit_three` needs the kernel assertion: a simple `kG`-submodule `N` whose
kernel is `S`-invariant is acted on trivially.  This is the draft's "single type" argument,
which we prove for every such `N` whose support (for an equivariant coordinate map `Φ`) has
size at most two (`fixOn_of_support`); the draft has size at most one.

* The support of `N` is invariant under `i ↦ i - 1`, as the kernel is `ρ`-invariant
  (`dTriv_twist_ρ`).  A nonempty subset of the three coordinates invariant under `i ↦ i - 1`
  has three elements, so the support is empty.  Only `ρ` is used here.
* `commute_of_dTriv`: all `D_i` act trivially on `N`, and so does `ker Φ`, which lies in the
  preimage of every `D_i` (`DTriv.ker`).  As `Φ([g, h]) ∈ J' = D₀D₁D₂` (Lemma 6.1,
  `coord_commutator`), the operators of `G` on `N` commute.
* `fixOn_of_commute`: these operators `T(g)` lie in the finite division ring `End(N)` (Schur's
  lemma), a field (little Wedderburn), and `G/ker T` embeds in it, so it is cyclic
  (`isCyclic_of_divisionRing`).  The kernel is `S`-stable, so `ρ` and `σ` act on `G/ker T`,
  by power maps since it is cyclic (`MonoidHom.map_cyclic`).  These commute, and
  `σρσ = ρ²` makes `ρ` act trivially.  For `m = g⁻¹g^σ`, triality then gives
  `T(m)³ = T(m m^ρ m^{ρ²}) = 1`.  In characteristic three `(T(m) - 1)³ = T(m)³ - 1 = 0`, so
  `T(m) = 1` (`eq_one_of_pow_three`).  This elementwise form is all that is used of the
  draft's "order prime to three".  So `T` is trivial on `M(G)` and its `ρ`-conjugates, which
  generate `[G, S] ⊇ G` (`commS_eq_closure_transl3`).  The draft's "`H` inherits triality and
  `H = [H,S]`" is used in this form, inside `G`: `H` is never formed as a group with triality.

The draft's "As before, the ordinary restriction of `V` is semisimple, with one `S`-orbit of
types", "The kernel on `W` is `S`-stable because its type is invariant" and "Semisimplicity
yields `V^Γ = V`" are covered inside `orbit_three`, which assumes no semisimplicity and does
not use a single orbit of types.  Its second step excludes `Cρ = C` for the isotypic component
`C` of a simple `kG`-submodule `N`.  Then `Cσ = C` as well (by its first step), so `C` is
combined-invariant and `C = U` by combined simplicity: `U` is one isotypic component, which is
the semisimplicity that "Semisimplicity yields `V^Γ = V`" uses.  An element of `G` fixing `N`
pointwise then fixes `U` pointwise (`fix_isotypic`).  So the kernel on `N` is the kernel on
`U`, which is `S`-stable; the kernel assertion makes `G` act trivially on `N`, hence on `U`,
contradicting the nontrivial action.

## The last factor

* `terminal_simple`: a finite admissible combined-simple module `U ≠ 0` of characteristic
  three with `U^G = 0` and `P_G(U) = 0`, whose constituents have support of size at most two,
  does not exist.  `U^G = 0` makes `G` act nontrivially, so `E(U) = 0` by Lemma 4.1
  (`simplemark`); the kernel assertion holds (`fixOn_of_support`); `orbit_three` gives a
  simple component `U₀` fixed pointwise by `σ`, a nonzero `G`-submodule of `U⁺`,
  contradicting `P_G(U) = 0`.  The draft's "single type" case is excluded inside
  `orbit_three` (its step `Cρ = C`), through the kernel assertion and the nontrivial action;
  `U^G = 0` (the draft's `V^Γ = 0`) is used for the latter.
* `terminal_minimal` treats a minimal nonzero combined submodule `V` of a module `Y`, as the
  subquotient `V/0`: constituents of `V` are constituents of `Y`, with the same kernels.
* `Tower` collects the conclusions of Proposition 5.2 and its proof that §6 uses: finite
  admissible layers `Λ i` of characteristic three (the draft's `Λ_{i+1}`), `X = Λ 0 = vkG`
  cyclic on `v ∈ E(X)`, `G`-equivariant surjections `Λ i ⊗ X ↠ Λ (i + 1)`, a nonzero layer
  `Λ d`, and `V^G = 0` and `P_G(V) = 0` for every simple combined submodule `V ≤ Λ d`.
* `tower_false` combines the induction on degrees (`support_degrees`) and `terminal_minimal`.
  `finiteDoro_of_tower` is Theorem 1.1 (`FiniteDoro`), assuming Theorem 3.4 (`Q0`) and
  Proposition 5.2 in the form of `Tower`, for a finite group `G` with triality and
  `G = [G, S]` (the draft's `Γ`, or `G` itself), inside an ambient group generated by `G`,
  `ρ` and `σ`.  `LowerCentral.lean` builds a `Tower` for the multiplication group `G` from
  the inputs from the loop (`LoopInputs.tower`).
* Neither needs `G` to act faithfully on `X`, nor the draft's argument that `Γ₀` is a normal
  `3`-group acting trivially on every simple module.  `fixOn_of_support` shows that the
  support of the single type is empty, and then `ker Φ` acts trivially on it, as it lies in
  the preimage of every `D_i` (`DTriv.ker`, in `commute_of_dTriv`).  Any support of size at
  most two makes `ker Φ` act trivially in the same way (`ker_of_card_support_le_two`).
  `terminal_simple` and `terminal_minimal` need only supports of size at most two, so in the
  last degree the union bound (`card_support_le_two`) could replace Lemma 6.2; `tower_false`
  still takes the bound from `support_degrees`.
-/

namespace Doro

open scoped commutatorElement

/-! ### Finite division rings -/

/-- **A group embedded in the multiplicative monoid of a finite division ring is cyclic**: it
is finite, and the division ring is a field (little Wedderburn), whose finite multiplicative
subgroups are cyclic. -/
theorem isCyclic_of_divisionRing {D Q : Type*} [DivisionRing D] [Finite D] [Group Q]
    (f : Q →* D) (hf : Function.Injective f) : IsCyclic Q := by
  have : Finite Q := Finite.of_injective f hf
  let _ : Field D := littleWedderburn D
  exact isCyclic_of_injective_ringHom f hf

/-- In a division ring of characteristic three, `x³ = 1` forces `x = 1`, since
`(x - 1)³ = x³ - 1`. -/
theorem eq_one_of_pow_three {D : Type*} [DivisionRing D] (h3 : (3 : D) = 0) {x : D}
    (hx : x ^ 3 = 1) : x = 1 := by
  have e : (x - 1) ^ 3 = x ^ 3 - 1 - 3 * (x ^ 2 - x) := by noncomm_ring
  rw [hx, h3, zero_mul, sub_zero, sub_self] at e
  exact sub_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 e)

/-! ### The single type: the kernel assertion -/

section SingleType

variable {𝔾 U : Type*} [Group 𝔾] [AddCommGroup U] {R : RightRep 𝔾 U} {F : S3Frame 𝔾}
  {G : Subgroup 𝔾}

/-- `i ↦ i - 1` is transitive on the three coordinates. -/
theorem fin3_mem_orbit : ∀ i j : Fin 3, j = i ∨ j = i - 1 ∨ j = i - 1 - 1 := by decide

theorem fixOn_mul {N : Submodule (opRing R G) U} {g h : 𝔾} (hg : fixOn N g)
    (hh : fixOn N h) : fixOn N (g * h) :=
  fun x hx => by rw [R.act_mul, hg x hx, hh x hx]

/-- **`H` is abelian by `J' = D₀D₁D₂`.**  If every `D_i` acts trivially on `N` (and hence so
does `ker Φ`, `DTriv.ker`), then the operators of `G` on `N` commute: `Φ([g, h])` lies in
`J' = K'³` (Lemma 6.1), so it is a product of elements of `D₀`, `D₁` and `D₂`, and `[g, h]`
acts trivially. -/
theorem commute_of_dTriv (hG : IsTriality F G) (hGS : G ≤ commS F G) {K : Type*} [Group K]
    {Φ : G →* (Fin 3 → K)} (hΦ : CoordMap F G Φ) {N : Submodule (opRing R G) U}
    (hD : ∀ i, DTriv Φ (fixOn N) i) :
    ∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ N, R.act g (R.act h x) = R.act h (R.act g x) := by
  intro g hg h hh x hx
  have hker : ∀ γ : G, Φ γ = 1 → fixOn N γ := DTriv.ker (hD 0)
  have hJ := hΦ.coordModel hG hGS
  set c : G := ⁅(⟨g, hg⟩ : G), (⟨h, hh⟩ : G)⁆ with hc
  -- `Φ(c) ∈ J' = K'³` (Lemma 6.1)
  have hcJ : Φ c ∈ Subgroup.pi Set.univ fun _ => commutator K := by
    rw [← coord_commutator hJ, hc, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (MonoidHom.mem_range.2 ⟨_, rfl⟩)
      (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  -- each `Pi.mulSingle i (Φ c i)` lies in `D_i ⊆ J`, so it is `Φ γᵢ` for some `γᵢ ∈ G`,
  -- which acts trivially
  have hDi : ∀ i, ∃ γ : G, Φ γ = Pi.mulSingle i (Φ c i) ∧ fixOn N γ := fun i => by
    have hci := (Subgroup.mem_pi _).1 hcJ i (Set.mem_univ i)
    obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.1 (mulSingle_commutator_mem_J hJ i hci)
    exact ⟨γ, hγ, hD i γ ⟨_, hci, hγ⟩⟩
  obtain ⟨γ₀, h₀, f₀⟩ := hDi 0
  obtain ⟨γ₁, h₁, f₁⟩ := hDi 1
  obtain ⟨γ₂, h₂, f₂⟩ := hDi 2
  -- so `c (γ₀ γ₁ γ₂)⁻¹ ∈ ker Φ`, and `c` acts trivially on `N`
  have hk : Φ (c * (γ₀ * γ₁ * γ₂)⁻¹) = 1 := by
    simp only [map_mul, map_inv, h₀, h₁, h₂]
    rw [← eq_mulSingle_three (Φ c), mul_inv_cancel]
  have hcN : fixOn N (c : 𝔾) := by
    have e : c = c * (γ₀ * γ₁ * γ₂)⁻¹ * γ₀ * γ₁ * γ₂ := by group
    rw [e]
    exact fixOn_mul (fixOn_mul (fixOn_mul (hker _ hk) f₀) f₁) f₂
  -- `gh = c (hg)`
  have e : g * h = (c : 𝔾) * (h * g) := by
    rw [hc]
    simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have := congrArg (fun t => R.act t x) e
  simp only [R.act_mul, hcN x hx] at this
  exact this.symm

/-- **A cyclic image with `S`-stable kernel is trivial** (draft: "A finite abelian group acting
faithfully and irreducibly over `k` is cyclic … As `Aut(H)` is abelian, `ρ` acts trivially.
Triality now gives `(h⁻¹h^σ)³ = 1` for all `h ∈ H`, so `σ` acts trivially as well.  Thus
`H = 1`.").  Let `N` be a simple `kG`-submodule of a finite module of characteristic three on
which the operators of `G` commute, with `S`-invariant kernel.  The operators `T(g)` lie in the
finite division ring `End(N)`, and `G/ker T` embeds in it, so it is cyclic.  `ρ` and `σ` act
on it by power maps, which commute, so `σρσ = ρ²` makes `ρ` act trivially.  For
`m = g⁻¹g^σ`, `T(m)³ = 1` by triality, so `T(m) = 1` in characteristic three.  `T` is then
trivial on `M(G)` and its `ρ`-conjugates, which generate `[G, S] ⊇ G`. -/
theorem fixOn_of_commute (hG : IsTriality F G) (hGS : G ≤ commS F G) [Finite U]
    (h3 : Char3 U) {N : Submodule (opRing R G) U} (hN : IsSimpleModule (opRing R G) N)
    (hcomm : ∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ N, R.act g (R.act h x) = R.act h (R.act g x))
    (hstab : ∀ g ∈ G, fixOn N g → fixOn N (rc g F.ρ) ∧ fixOn N (rc g F.σ)) :
    ∀ g ∈ G, fixOn N g := by
  classical
  -- the operator `T γ` of `γ ∈ G` on `N`, in the division ring `End(N)` (Schur's lemma)
  let A : G → (N →+ N) := fun γ =>
    { toFun := fun x => ⟨R.act γ x, act_mem_sub R G N γ.property x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let T : G →* Module.End (opRing R G) N :=
    { toFun := fun γ => { A γ with
        map_smul' := map_smul_of_act R G (A γ) fun m hm x =>
          hcomm γ γ.property m hm x x.property }
      map_one' := LinearMap.ext fun x => Subtype.ext (R.act_one _)
      map_mul' := fun γ δ => LinearMap.ext fun x => Subtype.ext (by
        change R.act ((γ : 𝔾) * δ) x = R.act γ (R.act δ x)
        rw [R.act_mul]
        exact (hcomm γ γ.property δ δ.property x x.property).symm) }
  have hT1 : ∀ γ : G, T γ = 1 ↔ fixOn N γ := fun γ =>
    ⟨fun h x hx => congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩),
      fun h => LinearMap.ext fun x => Subtype.ext (h x x.property)⟩
  have : Finite (Module.End (opRing R G) N) :=
    Finite.of_injective (fun f : Module.End (opRing R G) N => (f : N → N))
      DFunLike.coe_injective
  have h30 : (3 : Module.End (opRing R G) N) = 0 := by
    rw [show (3 : Module.End (opRing R G) N) = 1 + 1 + 1 by norm_num]
    exact LinearMap.ext fun x => Subtype.ext (h3 x)
  -- `ρ` and `σ` act on `G ⧸ ker T`, which embeds in `End(N)`, so it is cyclic
  set C := T.ker with hC
  set cρ := conjHom G F.ρ hG.conj_ρ with hcρ
  set cσ := conjHom G F.σ hG.conj_σ with hcσ
  have hCρ : C ≤ C.comap cρ := fun γ hγ =>
    MonoidHom.mem_ker.2 ((hT1 _).2 (hstab γ γ.property ((hT1 γ).1 (MonoidHom.mem_ker.1 hγ))).1)
  have hCσ : C ≤ C.comap cσ := fun γ hγ =>
    MonoidHom.mem_ker.2 ((hT1 _).2 (hstab γ γ.property ((hT1 γ).1 (MonoidHom.mem_ker.1 hγ))).2)
  let θρ : G ⧸ C →* G ⧸ C := QuotientGroup.map C C cρ hCρ
  let θσ : G ⧸ C →* G ⧸ C := QuotientGroup.map C C cσ hCσ
  have hθρ : ∀ γ : G, θρ γ = cρ γ := fun γ => QuotientGroup.map_mk _ _ _ _ γ
  have hθσ : ∀ γ : G, θσ γ = cσ γ := fun γ => QuotientGroup.map_mk _ _ _ _ γ
  let f : G ⧸ C →* Module.End (opRing R G) N := QuotientGroup.lift C T le_rfl
  have hf1 : ∀ γ : G, f γ = T γ := fun γ => QuotientGroup.lift_mk _ _ γ
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [hf1, hf1] at hab
    refine QuotientGroup.eq.2 (MonoidHom.mem_ker.2 ?_)
    rw [map_mul, ← hab, ← map_mul, inv_mul_cancel, map_one]
  have : IsCyclic (G ⧸ C) := isCyclic_of_divisionRing (D := Module.End (opRing R G) N) f hf
  -- `θρ` and `θσ` are power maps, so they commute
  obtain ⟨a, ha⟩ := θρ.map_cyclic
  obtain ⟨b, hb⟩ := θσ.map_cyclic
  have hcommθ : ∀ q, θρ (θσ q) = θσ (θρ q) := fun q => by
    simp only [ha, hb]
    rw [← zpow_mul, ← zpow_mul, mul_comm]
  -- the relations `σ² = 1`, `σρ = ρ²σ` and `ρ³ = 1`
  have hσσ : ∀ q, θσ (θσ q) = q := fun q => by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [hθσ]
    congr 1
    apply Subtype.ext
    change rc (rc (γ : 𝔾) F.σ) F.σ = γ
    rw [rc_rc, F.σσ']
    simp [rc]
  have hρσ : ∀ q, θρ (θσ q) = θσ (θρ (θρ q)) := fun q => by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [hθσ, hθρ]
    congr 1
    apply Subtype.ext
    change rc (rc (γ : 𝔾) F.σ) F.ρ = rc (rc (rc (γ : 𝔾) F.ρ) F.ρ) F.σ
    rw [rc_rc, rc_rc, rc_rc, F.σρ']
  have hρρρ : ∀ q, θρ (θρ (θρ q)) = q := fun q => by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [hθρ]
    congr 1
    apply Subtype.ext
    change rc (rc (rc (γ : 𝔾) F.ρ) F.ρ) F.ρ = γ
    rw [rc_rc, rc_rc, F.ρρρ']
    simp [rc]
  -- so `ρ` acts trivially on `G ⧸ ker T`: `T(g^ρ) = T(g)`
  have hρρ : ∀ q, θρ (θρ q) = θρ q := fun q =>
    calc θρ (θρ q) = θσ (θσ (θρ (θρ q))) := (hσσ _).symm
      _ = θσ (θρ (θσ q)) := by rw [← hρσ]
      _ = θσ (θσ (θρ q)) := by rw [hcommθ]
      _ = θρ q := hσσ _
  have hρ1 : ∀ q, θρ q = q := fun q =>
    calc θρ q = θρ (θρ (θρ q)) := by rw [hρρ, hρρ]
      _ = q := hρρρ q
  have hρT : ∀ γ : G, T (cρ γ) = T γ := fun γ => by
    rw [← hf1, ← hf1, ← hθρ, hρ1]
  -- `T(m) = 1` for `m = g⁻¹ g^σ`: `T(m)³ = T(m m^ρ m^{ρ²}) = 1` by triality
  have hm : ∀ γ : G, T ⟨tr F.σ γ, tr_mem F G hG γ.property⟩ = 1 := by
    intro γ
    set m : G := ⟨tr F.σ γ, tr_mem F G hG γ.property⟩ with hm_def
    have e : m * cρ m * cρ (cρ m) = 1 := by
      apply Subtype.ext
      have h := hG.tri γ γ.property
      change tr F.σ γ * rc (tr F.σ γ) F.ρ * rc (rc (tr F.σ γ) F.ρ) F.ρ = 1
      rw [rc_rc]
      exact h
    have hm3 : T m ^ 3 = 1 := by
      have := congrArg T e
      simp only [map_mul, map_one, hρT] at this
      rw [pow_three']
      exact this
    exact eq_one_of_pow_three (D := Module.End (opRing R G) N) h30 hm3
  -- `T` is trivial on `M(G) ∪ M(G)^ρ ∪ M(G)^{ρ²}`, which generates `[G, S] ⊇ G`
  have hle : commS F G ≤ T.ker.map G.subtype := by
    rw [commS_eq_closure_transl3 F G hG, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl | rfl | rfl⟩
    · exact ⟨⟨tr F.σ x, tr_mem F G hG hx⟩, hm ⟨x, hx⟩, rfl⟩
    · exact ⟨cρ ⟨tr F.σ x, tr_mem F G hG hx⟩, (hρT _).trans (hm ⟨x, hx⟩), rfl⟩
    · exact ⟨cρ (cρ ⟨tr F.σ x, tr_mem F G hG hx⟩),
        ((hρT _).trans (hρT _)).trans (hm ⟨x, hx⟩), rc_rc _ _ _⟩
  intro g hg
  obtain ⟨δ, hδ, rfl⟩ := hle (hGS hg)
  exact (hT1 δ).1 (MonoidHom.mem_ker.1 hδ)

/-- **The kernel assertion for the last factor** (draft: "Its support is `S`-invariant and has
size at most one.  Since `S` acts transitively on the three coordinates, the support is
empty"; the single type itself comes from `orbit_three`), for an equivariant coordinate map
`Φ`.  Let `N` be a simple `kG`-submodule with `S`-invariant kernel and support of size at most
two.  The support is invariant under `i ↦ i - 1` (`dTriv_twist_ρ`), so it is empty; the
operators of `G` on `N` commute (`commute_of_dTriv`), and `G` acts trivially on `N`
(`fixOn_of_commute`). -/
theorem fixOn_of_support (hG : IsTriality F G) (hGS : G ≤ commS F G) [Finite U]
    (h3 : Char3 U) {K : Type*} [Group K] {Φ : G →* (Fin 3 → K)} (hΦ : CoordMap F G Φ)
    {N : Submodule (opRing R G) U} (hN : IsSimpleModule (opRing R G) N)
    (hstab : ∀ g ∈ G, fixOn N g → fixOn N (rc g F.ρ) ∧ fixOn N (rc g F.σ))
    (hsupp : (support Φ (fixOn N)).card ≤ 2) :
    ∀ g ∈ G, fixOn N g := by
  -- the kernel is invariant under conjugation by `ρ²`
  have hinv : ∀ g ∈ G, fixOn N g ↔ fixOn N (rc g (F.ρ * F.ρ)) := fun g hg =>
    ⟨fun h => by
      have h2 := (hstab _ (hG.conj_ρ g hg) (hstab g hg h).1).1
      rwa [rc_rc] at h2,
     fun h => by
      have h1 := (hstab _ (hG.conj_ρρ hg) h).1
      rwa [rc_rc, F.ρ_cube, show rc g 1 = g by simp [rc]] at h1⟩
  -- so the support is invariant under `i ↦ i - 1`, and it is empty
  have hD : ∀ i, DTriv Φ (fixOn N) i := by
    intro i
    by_contra hi
    have hi' : ∀ j, ¬ DTriv Φ (fixOn N) j → ¬ DTriv Φ (fixOn N) (j - 1) := fun j hj h =>
      hj ((dTriv_twist_ρ hΦ hG hinv j).2 h)
    have huniv : support Φ (fixOn N) = Finset.univ := by
      refine Finset.eq_univ_of_forall fun j => mem_support.2 ?_
      rcases fin3_mem_orbit i j with rfl | rfl | rfl
      · exact hi
      · exact hi' _ hi
      · exact hi' _ (hi' _ hi)
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hsupp
    omega
  exact fixOn_of_commute hG hGS h3 hN (commute_of_dTriv hG hGS hΦ hD) hstab

end SingleType

/-! ### The last factor -/

section Terminal

/-- **The terminal contradiction for a combined-simple module**, assuming Theorem 3.4 (`Q0`).
No finite admissible combined-simple module `U ≠ 0` of characteristic three has `U^G = 0`,
`P_G(U) = 0` (no nonzero `G`-submodule inside `U⁺`), and constituents of support of size at
most two, for an equivariant coordinate map `Φ` (the draft has size at most one).  `U^G = 0`
makes `G` act nontrivially, so `E(U) = 0` (Lemma 4.1, `simplemark`); the kernel assertion holds
(`fixOn_of_support`); `orbit_three` gives a simple component `U₀` fixed pointwise by `σ`,
inside `P_G(U) = 0`. -/
theorem terminal_simple (hQ0 : Q0) {𝔾 U : Type} [Group 𝔾] [AddCommGroup U] [Finite U]
    (R : RightRep 𝔾 U) (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hGfin : (G : Set 𝔾).Finite)
    (hG : IsTriality F G) (hGS : G ≤ commS F G) (h3 : Char3 U) (hadm : Admissible R F G)
    (hsimple : ∀ W : AddSubgroup U, (∀ g ∈ G, ∀ w ∈ W, R.act g w ∈ W) →
      (∀ w ∈ W, R.act F.ρ w ∈ W) → (∀ w ∈ W, R.act F.σ w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hU : ∃ x : U, x ≠ 0) (hfix : ∀ x : U, (∀ g ∈ G, R.act g x = x) → x = 0)
    (hpos : ∀ W : AddSubgroup U, GStable R G W → (∀ w ∈ W, R.act F.σ w = w) → W = ⊥)
    {K : Type*} [Group K] {Φ : G →* (Fin 3 → K)} (hΦ : CoordMap F G Φ)
    (hsupp : ∀ Z₁ Z₂ : AddSubgroup U, SimpleSQ R G Z₁ Z₂ →
      (support Φ (KerSQ R Z₁ Z₂)).card ≤ 2) :
    False := by
  -- `G` acts nontrivially, as `U ≠ 0` has no fixed vectors
  have hnt : ∃ g ∈ G, ∃ x, R.act g x ≠ x := by
    obtain ⟨x, hx⟩ := hU
    by_contra h
    push Not at h
    exact hx (hfix x fun g hg => h g hg x)
  -- `E(U) = 0` by Lemma 4.1
  have hE : ∀ u, R.act F.ρ u = u → R.act F.σ u = -u → u = 0 := by
    intro u hu1 hu2
    by_contra hu0
    obtain ⟨g, hg, x, hx⟩ := hnt
    exact hx ((simplemark hQ0 R F G hGfin hG hGS h3 hadm hsimple hu0 hu1 hu2).1 g hg x)
  -- the kernel assertion
  have hkerN : ∀ N : Submodule (opRing R G) U, IsSimpleModule (opRing R G) N →
      (∀ g ∈ G, (∀ x ∈ N, R.act g x = x) →
        (∀ x ∈ N, R.act (rc g F.ρ) x = x) ∧ (∀ x ∈ N, R.act (rc g F.σ) x = x)) →
      ∀ g ∈ G, ∀ x ∈ N, R.act g x = x := by
    intro N hN hstab
    have hsN := simpleSQ_bot_of_isSimpleModule hN
    have hk : ∀ g ∈ G, KerSQ R ⊥ N.toAddSubgroup g ↔ fixOn N g := fun g _ =>
      kerSQ_bot_iff _ g
    refine fixOn_of_support hG hGS h3 hΦ hN hstab ?_
    rw [← support_congr hk]
    exact hsupp _ _ hsN
  -- the orbit assertions: a simple component `U₀` fixed pointwise by `σ`
  obtain ⟨U₀, -, -, -, -, -, -, hσfix, -, -, hU₀s, -, -⟩ :=
    orbit_three F hG h3 hsimple hE hnt hkerN
  have hU₀ : U₀ ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.1 (IsSimpleModule.nontrivial (opRing R G) U₀)
  -- it lies in `P_G(U) = 0`
  have h0 := hpos U₀.toAddSubgroup (fun g hg y hy => act_mem_sub R G U₀ hg hy) hσfix
  refine hU₀ (eq_bot_iff.2 fun x hx => ?_)
  have hx' : x ∈ U₀.toAddSubgroup := hx
  rw [h0, AddSubgroup.mem_bot] at hx'
  exact (Submodule.mem_bot _).2 hx'

/-- **The terminal contradiction for a minimal combined submodule** (draft: "choose a nonzero
minimal combined submodule `V` of the actual subgroup `γ_d(N) = Λ_d`.  We have `V^Γ = 0` and
`P_Γ(V) = 0` by Proposition 5.2"), assuming Theorem 3.4 (`Q0`).  Let `V` be a nonzero minimal
combined submodule of a finite admissible module `Y` of characteristic three, with `V^G = 0`
and no nonzero `G`-submodule inside `V⁺`.  If the constituents of `Y` have support of size at
most two, this is impossible: apply `terminal_simple` to the subquotient `V/0`, whose
constituents are constituents of `Y` with the same kernels (`simpleSQ_preSQ`,
`kerSQ_preSQ_iff`). -/
theorem terminal_minimal (hQ0 : Q0) {𝔾 Y : Type} [Group 𝔾] [AddCommGroup Y] [Finite Y]
    (R : RightRep 𝔾 Y) (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hGfin : (G : Set 𝔾).Finite)
    (hG : IsTriality F G) (hGS : G ≤ commS F G)
    (hgen : Subgroup.closure ((G : Set 𝔾) ∪ {F.ρ, F.σ}) = ⊤) (h3 : Char3 Y)
    (hadm : Admissible R F G) {K : Type*} [Group K] {Φ : G →* (Fin 3 → K)}
    (hΦ : CoordMap F G Φ)
    (hsupp : ∀ Z₁ Z₂ : AddSubgroup Y, SimpleSQ R G Z₁ Z₂ →
      (support Φ (KerSQ R Z₁ Z₂)).card ≤ 2)
    {V : AddSubgroup Y} (hV0 : V ≠ ⊥) (hVG : GStable R G V)
    (hVρ : ∀ x ∈ V, R.act F.ρ x ∈ V) (hVσ : ∀ x ∈ V, R.act F.σ x ∈ V)
    (hVmin : ∀ W : AddSubgroup Y, W ≤ V → GStable R G W → (∀ x ∈ W, R.act F.ρ x ∈ W) →
      (∀ x ∈ W, R.act F.σ x ∈ W) → W = ⊥ ∨ W = V)
    (hfix : ∀ x ∈ V, (∀ g ∈ G, R.act g x = x) → x = 0)
    (hpos : ∀ W : AddSubgroup Y, W ≤ V → GStable R G W → (∀ x ∈ W, R.act F.σ x = x) →
      W = ⊥) :
    False := by
  have hVst : R.Stable V := stable_of_combined R F G hgen V hVG hVρ hVσ
  have hsimple := subquot_simple R (stable_bot R) hVst F G hgen bot_le fun Z hZ _ hZV => by
    rcases hVmin Z hZV.le (fun g _ => hZ g) (hZ F.ρ) (hZ F.σ) with h | h
    · exact h
    · exact absurd h hZV.ne
  refine terminal_simple hQ0 (subquot R ⊥ (stable_bot R) V hVst) F G hGfin hG hGS
    (char3_sub (char3_quot h3 ⊥) _)
    (admissible_sub _ F G hG _ _ (admissible_quot R F G hG ⊥ (stable_bot R) hadm)) hsimple
    ?_ ?_ ?_ hΦ ?_
  · -- `V/0 ≠ 0`
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ V, y ≠ 0 := by
      by_contra h
      push Not at h
      exact hV0 (eq_bot_iff.2 fun y hy => (AddSubgroup.mem_bot).2 (h y hy))
    exact ⟨sqMk ⊥ V y hy, fun h => hy0 ((AddSubgroup.mem_bot).1 ((sqMk_eq_zero hy).1 h))⟩
  · -- `(V/0)^G = 0`
    intro z hz
    obtain ⟨y, hy, rfl⟩ := sqMk_surj z
    refine (sqMk_eq_zero hy).2 ((AddSubgroup.mem_bot).2 (hfix y hy fun g hg => ?_))
    have := hz g hg
    rw [subquot_act, sqMk_eq_iff, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this
  · -- `P_G(V/0) = 0`
    intro W hW hWσ
    have hP := hpos (preSQ ⊥ V W) (preSQ_le W) (gStable_preSQ R G (stable_bot R) hVst hW)
      fun x ⟨hx, hxW⟩ => by
        have := hWσ _ hxW
        rw [subquot_act, sqMk_eq_iff, AddSubgroup.mem_bot, sub_eq_zero] at this
        exact this
    refine eq_bot_iff.2 fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := sqMk_surj z
    have hy' : y ∈ preSQ ⊥ V W := ⟨hy, hz⟩
    rw [hP] at hy'
    exact (AddSubgroup.mem_bot).2 ((sqMk_eq_zero hy).2 hy')
  · -- the constituents of `V/0` have support of size at most two
    intro A₁ A₂ hs
    rw [support_congr fun g _ => (kerSQ_preSQ_iff R (stable_bot R) hVst g).symm]
    exact hsupp _ _ (simpleSQ_preSQ bot_le hs)

end Terminal

/-! ### Proposition 5.2 as a hypothesis, and Theorem 1.1 -/

section Tower

open TensorProduct

/-- **The conclusions of Proposition 5.2 and its proof** that §6 uses, for a group `G` with
triality: the draft's `Γ`, or the multiplication group `G` itself, for which
`LoopInputs.tower` builds a `Tower`.  The layers `Λ i` are the draft's `Λ_{i+1}`, so
`Λ 0 = X`; they are finite admissible modules of characteristic three.  `X` is cyclic over
`kG` on `v ∈ E(X)`, and there are `G`-equivariant surjections `Λ i ⊗ X ↠ Λ (i + 1)` (over
`ℤ`, which for groups of exponent three is the tensor product over `𝔽₃`).  `Λ d` is nonzero
(the draft's `Λ_{d+1}`, with `d + 1` the class of `N`), and every simple combined submodule
`V ≤ Λ d` has `V^G = 0` and contains no nonzero `G`-submodule of `V⁺ = ker(σ - 1)`.
Combined means stable under `G`, `ρ` and `σ`.  The draft also has `v ≠ 0` (which follows
from the fields: otherwise every layer is zero), equivariance under `S`, `Λ (d + 1) = 0` and
the faithfulness of `Γ` on `X` (the multiplication group is not faithful on `X`, as `N` acts
trivially); none of these is assumed. -/
structure Tower {𝔾 : Type} [Group 𝔾] (F : S3Frame 𝔾) (G : Subgroup 𝔾) where
  /-- The layers: `Λ i` is the draft's `Λ_{i+1}`. -/
  Λ : ℕ → Type
  [addCommGroup : ∀ i, AddCommGroup (Λ i)]
  [finite : ∀ i, Finite (Λ i)]
  /-- The action on the layers. -/
  R : ∀ i, RightRep 𝔾 (Λ i)
  char3 : ∀ i, Char3 (Λ i)
  admissible : ∀ i, Admissible (R i) F G
  /-- The generator `v ∈ E(X)` of `X = Λ 0` (in the draft the mark `v = tN'`; `v ≠ 0` is not
  assumed). -/
  v : Λ 0
  v_ρ : (R 0).act F.ρ v = v
  v_σ : (R 0).act F.σ v = -v
  cyclic : AddSubgroup.closure (Set.range fun g : G => (R 0).act g v) = ⊤
  /-- The surjections `f i : Λ i ⊗ X ↠ Λ (i + 1)`, the draft's `Λ_{i+1} ⊗ X ↠ Λ_{i+2}` (in the
  draft, induced by the group commutator). -/
  f : ∀ i, Λ i ⊗[ℤ] Λ 0 →+ Λ (i + 1)
  f_surj : ∀ i, Function.Surjective (f i)
  f_equiv : ∀ i, ∀ g ∈ G, ∀ t,
    (R (i + 1)).act g (f i t) = f i (((R i).tensor (R 0)).act g t)
  /-- The index of a nonzero layer `Λ d`: the draft's `Λ_{d+1}`, in the draft the last nonzero
  layer, `d + 1` being the class of `N`.  Nothing is assumed about `Λ (d + 1)`. -/
  d : ℕ
  nonzero : ∃ x : Λ d, x ≠ 0
  last : ∀ V : AddSubgroup (Λ d), V ≠ ⊥ → GStable (R d) G V →
    (∀ x ∈ V, (R d).act F.ρ x ∈ V) → (∀ x ∈ V, (R d).act F.σ x ∈ V) →
    (∀ W : AddSubgroup (Λ d), W ≤ V → GStable (R d) G W → (∀ x ∈ W, (R d).act F.ρ x ∈ W) →
      (∀ x ∈ W, (R d).act F.σ x ∈ W) → W = ⊥ ∨ W = V) →
    (∀ x ∈ V, (∀ g ∈ G, (R d).act g x = x) → x = 0) ∧
    (∀ W : AddSubgroup (Λ d), W ≤ V → GStable (R d) G W → (∀ x ∈ W, (R d).act F.σ x = x) →
      W = ⊥)

attribute [instance] Tower.addCommGroup Tower.finite

/-- **The end of §6**, assuming Theorem 3.4 (`Q0`): the conclusions of Proposition 5.2
(`Tower`) are contradictory, for a finite group `G` with triality and `G = [G, S]`, inside an
ambient group generated by `G`, `ρ` and `σ`.  Every constituent in every degree has support of
size at most one (`support_degrees`), and a minimal nonzero combined submodule of `Λ d` is
impossible (`terminal_minimal`).  The faithfulness of `G` on `X` is not needed: in the last
step the support of the single type is empty (`fixOn_of_support`), so the kernel of the
coordinate map acts trivially on it (`DTriv.ker`). -/
theorem tower_false (hQ0 : Q0) {𝔾 : Type} [Group 𝔾] (F : S3Frame 𝔾) (G : Subgroup 𝔾)
    (hGfin : (G : Set 𝔾).Finite) (hG : IsTriality F G) (hGS : G ≤ commS F G)
    (hgen : Subgroup.closure ((G : Set 𝔾) ∪ {F.ρ, F.σ}) = ⊤) (Tw : Tower F G) : False := by
  classical
  have : Finite (AddSubgroup (Tw.Λ Tw.d)) :=
    Finite.of_injective (fun Z : AddSubgroup (Tw.Λ Tw.d) => (Z : Set (Tw.Λ Tw.d)))
      SetLike.coe_injective
  -- a minimal nonzero combined submodule `V` of `Λ d`
  let cands : Set (AddSubgroup (Tw.Λ Tw.d)) := {V | V ≠ ⊥ ∧ GStable (Tw.R Tw.d) G V ∧
    (∀ x ∈ V, (Tw.R Tw.d).act F.ρ x ∈ V) ∧ (∀ x ∈ V, (Tw.R Tw.d).act F.σ x ∈ V)}
  obtain ⟨x₀, hx₀⟩ := Tw.nonzero
  have htop : (⊤ : AddSubgroup (Tw.Λ Tw.d)) ∈ cands := by
    refine ⟨fun h => hx₀ ?_, fun _ _ _ _ => AddSubgroup.mem_top _,
      fun _ _ => AddSubgroup.mem_top _, fun _ _ => AddSubgroup.mem_top _⟩
    rw [← AddSubgroup.mem_bot, ← h]
    exact AddSubgroup.mem_top x₀
  obtain ⟨V, ⟨hV0, hVG, hVρ, hVσ⟩, hVmin⟩ := cands.toFinite.exists_minimal ⟨⊤, htop⟩
  have hmin : ∀ W : AddSubgroup (Tw.Λ Tw.d), W ≤ V → GStable (Tw.R Tw.d) G W →
      (∀ x ∈ W, (Tw.R Tw.d).act F.ρ x ∈ W) → (∀ x ∈ W, (Tw.R Tw.d).act F.σ x ∈ W) →
      W = ⊥ ∨ W = V := fun W hWV hWG hWρ hWσ => by
    by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    · exact Or.inr (le_antisymm hWV (hVmin ⟨hW0, hWG, hWρ, hWσ⟩ hWV))
  obtain ⟨hfix, hpos⟩ := Tw.last V hV0 hVG hVρ hVσ hmin
  -- every constituent of `Λ d` has support of size at most one, by the induction on degrees
  have hsupp := support_degrees hQ0 F G hGfin hG hGS hgen Tw.Λ Tw.R Tw.char3 Tw.admissible
    Tw.v_ρ Tw.v_σ Tw.cyclic (fun i a x => Tw.f i (a ⊗ₜ[ℤ] x))
    (fun i => bilinGen_of_tensor (Tw.f_surj i) (Tw.f_equiv i)) Tw.d
  exact terminal_minimal hQ0 (Tw.R Tw.d) F G hGfin hG hGS hgen (Tw.char3 Tw.d)
    (Tw.admissible Tw.d) (coordMap_isCoordMap (R := Tw.R 0) hG)
    (fun Z₁ Z₂ hs => (hsupp Z₁ Z₂ hs).trans (by norm_num)) hV0 hVG hVρ hVσ hmin hfix hpos

/-- **Theorem 1.1 (`FiniteDoro`), assuming Theorem 3.4 (`Q0`) and Proposition 5.2.**
Proposition 5.2 is assumed in the form `h52`: a finite Moufang loop with trivial nucleus and
nontrivial commutant gives a finite group `G` with triality (the draft's `Γ`, or `G` itself),
`G = [G, S]`, inside an ambient group generated by `G`, `ρ` and `σ` (`Γ ⋊ S` or `G ⋊ S`),
with the conclusions of Proposition 5.2 and its proof (`Tower`).  These are contradictory
(`tower_false`).  As `FiniteDoro` makes `h52` hold vacuously, the content of this theorem is
`tower_false`, together with `h52` (in particular each field of `Tower`) following from
Proposition 5.2 and its proof.  `finiteDoro_of_loopInputs` (`LowerCentral.lean`) obtains
`h52` by proving the group-theoretic part of Proposition 5.2 (`LoopInputs.tower`), and
assumes, besides `Q0`, only what the draft takes from the loop. -/
theorem finiteDoro_of_tower (hQ0 : Q0)
    (h52 : ∀ (L : Type) [MoufangLoop L] [Finite L], nucleus L = {1} → commutant L ≠ {1} →
      ∃ (𝔾 : Type) (_ : Group 𝔾) (F : S3Frame 𝔾) (G : Subgroup 𝔾), (G : Set 𝔾).Finite ∧
        IsTriality F G ∧ G ≤ commS F G ∧ Subgroup.closure ((G : Set 𝔾) ∪ {F.ρ, F.σ}) = ⊤ ∧
          Nonempty (Tower F G)) :
    FiniteDoro := by
  intro L _ _ hN
  by_contra hC
  obtain ⟨𝔾, _, F, G, hGfin, hG, hGS, hgen, ⟨Tw⟩⟩ := h52 L hN hC
  exact tower_false hQ0 F G hGfin hG hGS hgen Tw

end Tower

end Doro
