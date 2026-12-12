import CatalogQuotient

/- Concrete non-Kerr horizon data on all lens spaces at every fixed negative cosmological constant. -/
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

theorem construction (hl : Λ < 0) (f : Full M) (t : Twisted M) (g : Full N)
    (u : Twisted N) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) :
    let X := build hl f t q
    let Y := build hl g u w
    (X.pair Y ↔ Resolution.Matches M N q w) ∧
    (X.metric Y ↔ Resolution.Matches M N q w) ∧
    (X.patch Y ↔ Original.SameProfile M N) := by
  intro X Y
  have a := build_code hl f t q
  have b := build_code hl g u w
  rw [X.pair_iff Y hl,X.metric_iff Y hl,X.patch_iff Y hl,matched t u,profile t u]
  have e : synchronized.r (X.code hl) (Y.code hl) ↔ synchronized.r (entry t q) (entry u w) :=
    ⟨fun h => synchronized.trans (synchronized.symm a) (synchronized.trans h b),
      fun h => synchronized.trans a (synchronized.trans h (synchronized.symm b))⟩
  have c := forget_label a
  have d := forget_label b
  exact ⟨e,e,fun h => unordered.trans (unordered.symm c) (unordered.trans h d),
    fun h => unordered.trans c (unordered.trans h (unordered.symm d))⟩

theorem excludes (hl : Λ < 0) (X : Input Λ) (h : ¬(X.code hl).1.onKerr)
    (w : (ZMod n)ˣ) (p : Kerr.Horizon) :
    ¬∃ φ : OpenPartialHomeomorph (Body X.H) (Spacetime w),
      φ.source.Nonempty ∧ CarriesOn (charts X.A X.F) (disks p.frame.space w) φ (-Λ) := by
  rintro ⟨φ,b,i⟩
  exact h ((polynomial (X.data hl).complete.2.1).mpr ((X.data hl).kerr_necessary p b i))

/-- The witness works at each negative constant and every lens label.
All the resulting geometries are locally isometric to one another.
Distinct labels at the same order remain globally distinct here. -/
theorem family (hl : Λ < 0) :
    ∃ (M : Space) (f : Full M) (t : Twisted M),
      Witness.IncreasingSecond M ∧
      ∀ (m n : ℕ) [NeZero m] [NeZero n] (q : (ZMod m)ˣ) (w : (ZMod n)ˣ),
        let X := build hl f t q
        let Y := build hl f t w
        Null.Vacuum5 X.A Λ X.F ∧ ¬(X.code hl).1.onKerr ∧
        (∀ p : Kerr.Horizon, ¬∃ φ : OpenPartialHomeomorph (Body X.H) (Spacetime w),
          φ.source.Nonempty ∧ CarriesOn (charts X.A X.F) (disks p.frame.space w) φ (-Λ)) ∧
        X.patch Y ∧ (X.metric Y ↔ m = n ∧ HEq w q) ∧ (X.pair Y ↔ m = n ∧ HEq w q) := by
  obtain ⟨M,f,t,_,_,e⟩ := Witness.exists_solution
  refine ⟨M,f,t,e,?_⟩
  intro m n _ _ q w X Y
  have h : ¬(X.code hl).1.onKerr := by
    intro l
    have u : (point t).onKerr := (eq_locus (forget_label (build_code hl f t q))).mp l
    exact e.excludes (u:=1) (b:=M) (by norm_num) (fun _ _ => by simp) ((polynomial t).mp u)
  obtain ⟨a,b,c⟩ := construction hl f t f t q w
  have g := (Atlas.classification q w f f t t).symm.trans (e.labels f t q w).1
  exact ⟨X.five hl,h,excludes hl X h w,c.mpr ⟨rfl,1,by norm_num,fun _ _ => by simp⟩,
    b.trans g,a.trans g⟩

#print axioms construction
#print axioms excludes
#print axioms family
end PC3461.Catalog
end
