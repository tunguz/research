import CatalogEndpoints

/- Admissible triples and lens labels, with their intrinsic order-two operations. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

/-- A shooting triple with a successful two-axis closing test. -/
@[ext] structure Point where
  K : ℝ
  axis : ℝ × ℝ
  ok : Admissible axis.1 axis.2 K

/-- The discrete datum is a unit residue, at a positive order. -/
structure Label where
  order : ℕ
  nz : NeZero order
  residue : (ZMod order)ˣ

attribute [instance] Label.nz

def tag (q : (ZMod m)ˣ) : Label := ⟨m,inferInstance,q⟩

theorem tag_eq : tag q = tag w ↔ m = n ∧ HEq w q := by
  constructor
  · intro e
    have l : m = n := congrArg Label.order e
    subst n
    exact ⟨rfl,heq_of_eq (by simpa [tag] using e.symm)⟩
  · rintro ⟨rfl,h⟩
    rw [eq_of_heq h]

def Label.inverse (D : Label) : Label := tag D.residue⁻¹

theorem Label.twice (D : Label) : D.inverse.inverse = D := by
  rcases D with ⟨n,i,q⟩
  change tag (q⁻¹)⁻¹ = tag q
  rw [inv_inv]

def point {M : Space} (t : Twisted M) : Point := ⟨M.K,first M,admissible t⟩

theorem Point.gives (X : Point) : ∃ (M : Space) (_ : Full M) (t : Twisted M), point t = X := by
  obtain ⟨M,f,t,e,h⟩ := models.mp X.ok
  exact ⟨M,f,t,Point.ext e h⟩

def Point.other (X : Point) := Classical.choose ((opposite_iff _).mp X.ok).exists

theorem Point.opposite (X : Point) : Opposite X.K X.axis X.other :=
  Classical.choose_spec ((opposite_iff _).mp X.ok).exists

theorem Point.other_eq {X : Point} {Y : ℝ × ℝ} (e : Opposite X.K X.axis Y) : X.other = Y :=
  ((opposite_iff _).mp X.ok).unique X.opposite e

def Point.flip (X : Point) : Point where
  K := X.K
  axis := X.other
  ok := by
    obtain ⟨hk,r,G,P,Q,h,hs,e,_⟩ := X.opposite.symm
    exact ⟨hk,r,G,P,Q,h,congrArg Prod.fst e,congrArg Prod.snd e,hs⟩

theorem Point.twice (X : Point) : X.flip.flip = X :=
  Point.ext rfl (Point.other_eq (X := X.flip) X.opposite.symm)

theorem point_last (t : Twisted M) : (point t).flip.axis = last M :=
  Point.other_eq (X := point t) (ends t)

/-- The Kerr locus is a polynomial equality in the shooting triple. -/
def Point.onKerr (X : Point) : Prop :=
  X.K = 4*X.axis.1*X.axis.2*(1-X.axis.1)*(X.axis.2-X.axis.1)

theorem Point.bounds (X : Point) :
    0 < X.axis.1 ∧ X.axis.1 < 1 ∧ 0 < X.axis.2 ∧ 0 < X.K ∧ X.K < 32/729 :=
  Negative.range X.ok

#print axioms tag_eq
#print axioms Label.twice
#print axioms Point.gives
#print axioms Point.opposite
#print axioms Point.other_eq
#print axioms Point.twice
#print axioms point_last
#print axioms Point.bounds
end PC3461.Catalog
end
