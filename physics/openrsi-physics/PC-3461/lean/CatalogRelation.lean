import CatalogPoints
import OriginalGerm

/- One involution on shooting triples for local isometry, with simultaneous inversion of the residue for global isometry. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

def upTo {X : Type*} (f : X → X) (h : Function.Involutive f) : Setoid X where
  r a b := a = b ∨ a = f b
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro a b (rfl|rfl)
      exact .inl rfl
      exact .inr (h b).symm
    · rintro a b c (rfl|rfl) (rfl|rfl)
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl (h c)

abbrev unordered := upTo Point.flip Point.twice

abbrev Entry := Point × Label

def exchange (x : Entry) : Entry := (x.1.flip,x.2.inverse)

theorem exchange_twice : Function.Involutive exchange := by
  intro x
  exact Prod.ext (Point.twice _) (Label.twice _)

abbrev synchronized := upTo exchange exchange_twice

def entry (t : Twisted M) (q : (ZMod m)ˣ) : Entry := (point t,tag q)

theorem direct_point (a : Twisted M) (b : Twisted N) :
    point a = point b ↔ M.K = N.K ∧ Same 1 M.G M.P M.Q N.G N.P N.Q := by
  constructor
  · intro h
    have k := congrArg Point.K h
    exact ⟨k,(direct k).mpr (congrArg Point.axis h)⟩
  exact fun h => Point.ext h.1 ((direct h.1).mp h.2)

theorem reverse_point (a : Twisted M) (b : Twisted N) :
    point a = (point b).flip ↔ M.K = N.K ∧ Same (-1) M.G M.P M.Q N.G N.P N.Q := by
  constructor
  · intro h
    have k : M.K = N.K := congrArg Point.K h
    exact ⟨k,(reverse k).mpr ((congrArg Point.axis h).trans (point_last b))⟩
  exact fun h => Point.ext h.1 (((reverse h.1).mp h.2).trans (point_last b).symm)

theorem profile (a : Twisted M) (b : Twisted N) :
    Original.SameProfile M N ↔ unordered.r (point a) (point b) := by
  change _ ↔ point a = point b ∨ point a = (point b).flip
  rw [direct_point,reverse_point]
  constructor
  · rintro ⟨k,u,hu,e⟩
    rcases sq_eq_one_iff.mp hu with rfl|rfl
    exact .inl ⟨k,e⟩
    exact .inr ⟨k,e⟩
  rintro (⟨k,h⟩|⟨k,h⟩)
  exact ⟨k,1,by norm_num,h⟩
  exact ⟨k,-1,by norm_num,h⟩

theorem matched (a : Twisted M) (b : Twisted N) :
    Resolution.Matches M N q w ↔ synchronized.r (entry a q) (entry b w) := by
  change _ ↔ (point a,tag q) = (point b,tag w) ∨ (point a,tag q) =
    ((point b).flip,tag w⁻¹)
  rw [Prod.mk.injEq,Prod.mk.injEq,direct_point,reverse_point,tag_eq,tag_eq]
  unfold Resolution.Matches
  have ne : (1:ℝ) ≠ -1 := by norm_num
  constructor
  · rintro ⟨rfl,k,u,hu,e,j⟩
    rcases sq_eq_one_iff.mp hu with rfl|rfl
    · exact .inl ⟨⟨k,e⟩,rfl,by simpa [Global.swap,ne] using j⟩
    · have eq : w = q⁻¹ := by simpa [Global.swap] using j
      exact .inr ⟨⟨k,e⟩,rfl,by rw [eq,inv_inv]⟩
  rintro (⟨⟨k,e⟩,rfl,j⟩|⟨⟨k,e⟩,rfl,j⟩)
  · exact ⟨rfl,k,1,by norm_num,e,by simpa [Global.swap,ne] using j⟩
  · have eq := eq_of_heq j
    exact ⟨rfl,k,-1,by norm_num,e,by simp [Global.swap,← eq]⟩

#print axioms exchange_twice
#print axioms direct_point
#print axioms reverse_point
#print axioms profile
#print axioms matched
end PC3461.Catalog
end
