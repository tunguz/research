import CatalogBranchCounts

/- Exact analytic test for an original global isometry class, including the lens label. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}



variable {Λ : ℝ}

def represents (hl : Λ < 0) (X : Input Λ) (z : Match.Triple) (q : Label) :=
  ((shooting (X.code hl).1).val=z ∧ (X.code hl).2=q) ∨
  ((shooting (X.code hl).1.flip).val=z ∧ (X.code hl).2.inverse=q)

theorem read_code (hl : Λ < 0) (X : Input Λ) (Y : Point) (q : Label) :
    represents hl X (shooting Y).val q ↔ synchronized.r (X.code hl) (Y,q) := by
  have e (a b : Point) : (shooting a).val=(shooting b).val ↔ a=b :=
    Subtype.val_injective.eq_iff.trans shooting.injective.eq_iff
  rw [represents,e,e]
  change _ ↔ X.code hl = (Y,q) ∨ X.code hl = exchange (Y,q)
  have i : X.code hl = exchange (Y,q) ↔ exchange (X.code hl)=(Y,q) :=
    ⟨fun h => by rw [h,exchange_twice],fun h => by rw [← h,exchange_twice]⟩
  rw [i,Prod.ext_iff,Prod.ext_iff]
  rfl

/-- The realizability test works at every negative cosmological
constant and for each prescribed lens label. -/
theorem realize (hl : Λ < 0) (z : Match.Triple) (q : Label) :
    (∃ i, z ∈ Match.domain i ∧ Match.residual i z=0) ↔
    ∃ X : Input Λ, represents hl X z q ∧ Null.Vacuum5 X.A Λ X.F ∧
      (∀ Y : Input Λ, represents hl Y z q ↔ X.metric Y) ∧
      (∀ a : X.H, Nat.card (FundamentalGroup X.H a)=q.order) ∧
      ((X.code hl).1.onKerr ↔ z.2.2=4*z.1*z.2.1*(1-z.1)*(z.2.1-z.1)) := by
  rw [← Match.admissible z.1 z.2.1 z.2.2]
  constructor
  · intro h
    let Z : Point := ⟨z.2.2,(z.1,z.2.1),h⟩
    obtain ⟨X,t⟩ := onto_entries hl (Z,q)
    refine ⟨X,(read_code hl X Z q).mpr t,X.five hl,fun Y => ?_,fun a => ?_,
      eq_locus (forget_label t)⟩
    · refine (read_code hl Y Z q).trans (Iff.trans ?_ (X.metric_iff Y hl).symm)
      exact ⟨fun d => synchronized.trans t (synchronized.symm d),
        fun d => synchronized.trans (synchronized.symm d) t⟩
    exact (fundamental hl X a).trans (eq_order t)
  rintro ⟨X,(⟨rfl,_⟩|⟨rfl,_⟩),_⟩
  · exact (X.code hl).1.ok
  exact (X.code hl).1.flip.ok

/-- A geometric isometry class has precisely the direct and reversed descriptions. -/
theorem describe (hl : Λ < 0) (X Y : Input Λ) :
    X.metric Y ↔ ∃ (i : Match.Index) (z : Match.Triple) (q : Label),
      z ∈ Match.domain i ∧ Match.residual i z=0 ∧ represents hl X z q ∧ represents hl Y z q := by
  rw [X.metric_iff Y hl]
  constructor
  · intro h
    let Z := (Y.code hl).1
    obtain ⟨i,d,v⟩ := (Match.admissible _ _ _).mp Z.ok
    exact ⟨i,(shooting Z).val,(Y.code hl).2,d,v,(read_code hl X Z _).mpr h,
      (read_code hl Y Z _).mpr (synchronized.refl _)⟩
  rintro ⟨i,z,q,d,v,x,y⟩
  let Z : Point := ⟨z.2.2,(z.1,z.2.1),(Match.admissible _ _ _).mpr ⟨i,d,v⟩⟩
  exact synchronized.trans ((read_code hl X Z q).mp x) (synchronized.symm ((read_code hl Y Z q).mp y))

#print axioms read_code
#print axioms realize
#print axioms describe
end PC3461.Catalog
end
