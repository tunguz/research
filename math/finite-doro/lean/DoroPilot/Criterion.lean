import DoroPilot.Basic

/-!
# The isotope criterion, equation (1) of the paper

Section 2 of the paper states the criterion of Grishkov and Zavarnitsine: a module `V` is
admissible exactly when `(σ - 1)(1 + τ_m + τ_m²) = 0` on `V` for every `m ∈ M(G)`, where
`τ_m = ρ² m ρ²`.  It then derives the criterion directly:

> Let `h = vg` ... Then `h⁻¹h^σ = wm` with `w = v(σ-1)g`. ... the triality identity for `wm`
> becomes `w(1+Θ+Θ²) = 0`, where `Θ = mρ²` ... `Θ'⁻¹ = τ_{m'}` for `m' = u⁻¹u^σ`, where
> `u = (g^{ρ²})⁻¹`.

We formalize this derivation in an ambient group.  `V` may be any subset; the derivation
does not use that `V` is abelian or normal (those properties are needed only to read the
multiplicative identity as the linear equation `(σ-1)(1+τ+τ²) = 0`, see `Module.lean`).

We also derive, from the definition alone, that `τ_m` has order dividing three and that
`m, m^ρ, m^{ρ²}` commute.  The paper cites the latter from [GZ09, §3, Lemma 2].
-/

namespace Doro

variable {𝔾 : Type*} [Group 𝔾]

/-- `h⁻¹h^σ = w m` with `w = (v⁻¹v^σ)^g` and `m = g⁻¹g^σ`. -/
theorem tr_mul (σ v g : 𝔾) : tr σ (v * g) = rc (tr σ v) g * tr σ g := by
  simp only [tr, rc]; group

/-- The whole computation of the paper's direct derivation, as one identity of words.
Writing `m = g⁻¹g^σ`, `Θ = mρ²` and `τ = τ_{m'}` with `m' = u⁻¹u^σ`, `u = (g^{ρ²})⁻¹`:
the triality expression for `vg` equals `(y y^τ y^{τ²})^g · Θ³`, where `y = v⁻¹v^σ`. -/
theorem key_identity (F : S3Frame 𝔾) (v g : 𝔾) :
    tr F.σ (v * g) * rc (tr F.σ (v * g)) F.ρ * rc (tr F.σ (v * g)) (F.ρ * F.ρ) =
      rc (tr F.σ v * rc (tr F.σ v) (tau F.ρ (tr F.σ (rc g (F.ρ * F.ρ))⁻¹)) *
            rc (tr F.σ v) (tau F.ρ (tr F.σ (rc g (F.ρ * F.ρ))⁻¹) *
                           tau F.ρ (tr F.σ (rc g (F.ρ * F.ρ))⁻¹))) g *
        ((tr F.σ g * F.ρ * F.ρ) * (tr F.σ g * F.ρ * F.ρ) * (tr F.σ g * F.ρ * F.ρ)) := by
  s3_simp F

/-- `Θ = mρ²` has `Θ³ = m m^ρ m^{ρ²}`; so the triality identity says `Θ³ = 1`. -/
theorem theta_cube (F : S3Frame 𝔾) (m : 𝔾) :
    (m * F.ρ * F.ρ) * (m * F.ρ * F.ρ) * (m * F.ρ * F.ρ) = m * rc m F.ρ * rc m (F.ρ * F.ρ) := by
  s3_simp F

/-- The per-element form of the criterion: if `g` satisfies the triality identity, then for
every `v`, the triality identity holds for `vg` iff `v` satisfies the norm equation for the
rotation `τ_{m'}`, `m' = u⁻¹u^σ`, `u = (g^{ρ²})⁻¹`. -/
theorem triId_mul_iff (F : S3Frame 𝔾) (v g : 𝔾) (hg : TriId F.ρ F.σ g) :
    TriId F.ρ F.σ (v * g) ↔ Norm3 F.σ (tau F.ρ (tr F.σ (rc g (F.ρ * F.ρ))⁻¹)) v := by
  have hΘ : (tr F.σ g * F.ρ * F.ρ) * (tr F.σ g * F.ρ * F.ρ) * (tr F.σ g * F.ρ * F.ρ) = 1 := by
    rw [theta_cube]; exact hg
  unfold TriId Norm3
  rw [key_identity F v g, hΘ, mul_one, rc_eq_one_iff]

/-- `(g^{ρ²})⁻¹` runs over `G` as `g` does: the inverse map is `u ↦ (u⁻¹)^ρ`. -/
theorem rc_rc_inv (F : S3Frame 𝔾) (u : 𝔾) : (rc (rc u⁻¹ F.ρ) (F.ρ * F.ρ))⁻¹ = u := by
  s3_simp F

theorem IsTriality.conj_ρρ {F : S3Frame 𝔾} {G : Subgroup 𝔾} (hG : IsTriality F G)
    {g : 𝔾} (hg : g ∈ G) : rc g (F.ρ * F.ρ) ∈ G := by
  rw [← rc_rc]; exact hG.conj_ρ _ (hG.conj_ρ g hg)

/-- **Criterion (1).**  Let `G` be a group with triality in the ambient group and `V` any
subset.  The triality identity holds for every product `vg` (`v ∈ V`, `g ∈ G`) iff every
`v ∈ V` satisfies the norm equation `v(σ-1)(1+τ_m+τ_m²) = 0` for every `m ∈ M(G)`,
including `m = 1`. -/
theorem admissible_iff (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) (V : Set 𝔾) :
    (∀ v ∈ V, ∀ g ∈ G, TriId F.ρ F.σ (v * g)) ↔
      ∀ u ∈ G, ∀ v ∈ V, Norm3 F.σ (tau F.ρ (tr F.σ u)) v := by
  constructor
  · intro h u hu v hv
    have hgG : rc u⁻¹ F.ρ ∈ G := hG.conj_ρ _ (G.inv_mem hu)
    have := (triId_mul_iff F v _ (hG.tri _ hgG)).1 (h v hv _ hgG)
    rwa [rc_rc_inv] at this
  · intro h v hv g hg
    exact (triId_mul_iff F v g (hG.tri g hg)).2 (h _ (G.inv_mem (hG.conj_ρρ hg)) v hv)

/-! ### Consequences of the triality identity -/

/-- `m^σ = m⁻¹` for a translation `m`. -/
theorem tr_conj_σ (F : S3Frame 𝔾) (g : 𝔾) : rc (tr F.σ g) F.σ = (tr F.σ g)⁻¹ := by
  s3_simp F

/-- `M(G)` is closed under inverses: `m⁻¹ = (g^σ)⁻¹ (g^σ)^σ`. -/
theorem tr_inv (F : S3Frame 𝔾) (g : 𝔾) : (tr F.σ g)⁻¹ = tr F.σ (rc g F.σ) := by
  s3_simp F

/-- `τ_m` is conjugate to `Θ⁻¹` for the translation of `g = (u⁻¹)^ρ`. -/
theorem tau_eq_conj (F : S3Frame 𝔾) (u : 𝔾) :
    tau F.ρ (tr F.σ u) =
      rc u⁻¹ F.ρ * (tr F.σ (rc u⁻¹ F.ρ) * F.ρ * F.ρ)⁻¹ * (rc u⁻¹ F.ρ)⁻¹ := by
  s3_simp F

/-- `τ_m³ = 1` for every `m ∈ M(G)`. -/
theorem tau_cube (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G) {u : 𝔾} (hu : u ∈ G) :
    tau F.ρ (tr F.σ u) * tau F.ρ (tr F.σ u) * tau F.ρ (tr F.σ u) = 1 := by
  have hgG : rc u⁻¹ F.ρ ∈ G := hG.conj_ρ _ (G.inv_mem hu)
  have hΘ := hG.tri _ hgG
  unfold TriId Norm3 at hΘ
  rw [← theta_cube] at hΘ
  rw [tau_eq_conj]
  set g := rc u⁻¹ F.ρ
  set Θ := tr F.σ g * F.ρ * F.ρ
  calc g * Θ⁻¹ * g⁻¹ * (g * Θ⁻¹ * g⁻¹) * (g * Θ⁻¹ * g⁻¹) = g * (Θ * Θ * Θ)⁻¹ * g⁻¹ := by group
    _ = 1 := by rw [hΘ]; group

/-- `τ_m³ = 1` reads `m m^{ρ²} m^ρ = 1`, the triality product in the reverse order. -/
theorem tau_cube_eq (F : S3Frame 𝔾) (m : 𝔾) :
    tau F.ρ m * tau F.ρ m * tau F.ρ m = F.ρ * F.ρ * (m * rc m (F.ρ * F.ρ) * rc m F.ρ) * F.ρ := by
  s3_simp F

/-- If both cyclic products `m m^ρ m^{ρ²}` and `m m^{ρ²} m^ρ` are trivial, then
`m, m^ρ, m^{ρ²}` commute pairwise. -/
theorem comm_of_norms (F : S3Frame 𝔾) (m : 𝔾) (hA : m * rc m F.ρ * rc m (F.ρ * F.ρ) = 1)
    (hB : m * rc m (F.ρ * F.ρ) * rc m F.ρ = 1) :
    rc m F.ρ * rc m (F.ρ * F.ρ) = rc m (F.ρ * F.ρ) * rc m F.ρ ∧
      m * rc m (F.ρ * F.ρ) = rc m (F.ρ * F.ρ) * m ∧
      m * rc m F.ρ = rc m F.ρ * m := by
  set a := rc m F.ρ with ha
  set b := rc m (F.ρ * F.ρ) with hb
  have hab : a * b = b * a := by
    calc a * b = m⁻¹ * (m * a * b) := by group
      _ = m⁻¹ * (m * b * a) := by rw [hA, hB]
      _ = b * a := by group
  have raρ : rc a F.ρ = b := by rw [ha, hb, rc_rc]
  have rbρ : rc b F.ρ = m := by rw [hb]; s3_simp F
  have hbm : b * m = m * b := by
    have := congrArg (fun x => rc x F.ρ) hab
    simp only [rc_mul, raρ, rbρ] at this
    exact this
  have hma : m * a = a * m := by
    have := congrArg (fun x => rc x F.ρ) hbm
    simp only [rc_mul, rbρ] at this
    rw [← ha] at this
    exact this
  exact ⟨hab, hbm.symm, hma⟩

/-- **[GZ09, §3, Lemma 2], commutation part, derived from the definition.**
For `m ∈ M(G)`, the elements `m, m^ρ, m^{ρ²}` commute pairwise. -/
theorem translations_commute (F : S3Frame 𝔾) (G : Subgroup 𝔾) (hG : IsTriality F G)
    {u : 𝔾} (hu : u ∈ G) :
    rc (tr F.σ u) F.ρ * rc (tr F.σ u) (F.ρ * F.ρ) = rc (tr F.σ u) (F.ρ * F.ρ) * rc (tr F.σ u) F.ρ ∧
      tr F.σ u * rc (tr F.σ u) (F.ρ * F.ρ) = rc (tr F.σ u) (F.ρ * F.ρ) * tr F.σ u ∧
      tr F.σ u * rc (tr F.σ u) F.ρ = rc (tr F.σ u) F.ρ * tr F.σ u := by
  apply comm_of_norms F
  · exact hG.tri u hu
  · have h := tau_cube F G hG hu
    rw [tau_cube_eq] at h
    have e : ∀ x : 𝔾, F.ρ * F.ρ * x * F.ρ = 1 → x = 1 := by
      intro x hx
      calc x = F.ρ⁻¹ * F.ρ⁻¹ * (F.ρ * F.ρ * x * F.ρ) * F.ρ⁻¹ := by group
        _ = 1 := by rw [hx, mul_one, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, F.ρ_cube, inv_one]
    exact e _ h

end Doro
