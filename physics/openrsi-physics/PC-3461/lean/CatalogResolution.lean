import CatalogLabels

/- Negative cosmological constant. The normalized shooting triples and lens data parametrize exactly the geometric isometry classes. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

open Original PC3461.Field
variable {Λ : ℝ}

theorem fundamental (hl : Λ < 0) (X : Input Λ) (p : X.H) :
    Nat.card (FundamentalGroup X.H p) = (X.code hl).2.order := by
  obtain ⟨e⟩ := (X.data hl).model.topology p
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (ZMod (X.data hl).order) = (X.data hl).order
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem same_local (hl : Λ < 0) (X Y : Input Λ) (p : Y.H) :
    Quotient.mk (metrics hl) Y ∈ sector hl (X.code hl).1 n ↔
      Nat.card (FundamentalGroup Y.H p) = n ∧ Y.patch X := by
  rw [in_sector,fundamental hl,Y.patch_iff X hl]

theorem global (hl : Λ < 0) (X Y : Input Λ) :
    let v := synchronized.r (X.code hl) (Y.code hl)
    (X.pair Y ↔ v) ∧ (X.metric Y ↔ v) ∧ (∀ a, X.sectionAt Y a ↔ v) ∧
    (∀ φ, Original.Preserves X.A X.F Y.A Y.F φ ↔
      ∃ (c d : ℝ) (u : X.H ≃ₜ Y.H), c≠0 ∧ HorizonIso X.A Y.A u ∧
        ∀ V R p, φ (V,R,p) = (c*V+d,R/c,u p)) :=
  ⟨X.pair_iff Y hl,X.metric_iff Y hl,X.section_iff Y hl,
    fun _ => (X.data hl).individual (Y.data hl)⟩

theorem kerr_iff (hl : Λ < 0) (X : Input Λ) :
    (X.code hl).1.onKerr ↔ ∃ p : Kerr.Horizon, p.Λ = Λ ∧
      ∃ φ : Body X.H ≃ₜ Spacetime (X.code hl).2.residue,
        Carries (charts X.A X.F) (disks p.frame.space (X.code hl).2.residue) φ (-Λ) :=
  (polynomial (X.data hl).complete.2.1).trans (X.data hl).kerr_global

theorem classification (hl : Λ < 0) :
    ∃ (h : Quotient (horizons hl) ≃ Quotient synchronized)
      (g : Quotient (metrics hl) ≃ Quotient synchronized)
      (l : Quotient (patches hl) ≃ Quotient unordered),
      ∀ X : Input Λ, h (Quotient.mk _ X) = Quotient.mk _ (X.code hl) ∧
        g (Quotient.mk _ X) = Quotient.mk _ (X.code hl) ∧
        l (Quotient.mk _ X) = Quotient.mk _ (X.code hl).1 :=
  ⟨horizonClasses hl,spacetimeClasses hl,localClasses hl,representatives hl⟩

#print axioms fundamental
#print axioms same_local
#print axioms global
#print axioms kerr_iff
#print axioms classification
end PC3461.Catalog
end
