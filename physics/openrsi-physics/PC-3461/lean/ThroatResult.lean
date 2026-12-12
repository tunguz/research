import ThroatAngles
import ThroatConstant

/- Local throat equivalence near one complete compact leaf has the
same existence criterion as global equivalence. The result does not
claim that each individual local map extends to the entire base. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {X Y : ℝ} {φ : Map q w}

theorem whole (ha : Twisted a) (hb : Twisted b) (loc : Local a b φ) (src : Complete φ X Y) :
    ∃ V R, φ '' leaf q X Y = leaf w V R := by
  by_cases vary : Varying a
  · obtain ⟨_,V,R,j,u,p,js,sg,_,eq⟩ := varying_leaf ha hb vary loc src
    refine ⟨V,R,Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy⟩,rfl⟩
      change x=X at hx
      change y=Y at hy
      obtain ⟨z,rfl⟩ := orbit_surj q z
      obtain ⟨s,hs⟩ := point_surj z
      rw [hx,hy,← hs,eq _ (coord_mem z)]
      exact ⟨rfl,rfl⟩
    rintro ⟨x,y,z⟩ ⟨hx,hy⟩
    change x=V at hx
    change y=R at hy
    obtain ⟨z,rfl⟩ := orbit_surj w z
    obtain ⟨s,hs⟩ := point_surj z
    let t := u*coord z
    have ht : t ∈ I := by
      have e := coord_mem z
      unfold t
      rcases sq_eq_one_iff.mp sg with rfl|rfl <;> constructor <;> linarith [e.1,e.2]
    have ut : u*t = coord z := by rw [show t = _ from rfl,← mul_assoc,← sq,sg,one_mul]
    let d := flipPlane (swap u) (j • (s-p))
    have hd : p+j • flipPlane (swap u) d = s := by
      have e (v) : flipPlane (swap u) (flipPlane (swap u) v) = v := by
        cases h : swap u <;> simp [flipPlane,LensLattice.flip]
      rw [show d = _ from rfl,e,smul_smul,← sq,js,one_smul,add_sub_cancel]
    exact ⟨(X,Y,orbit q (point t d)),⟨rfl,rfl⟩,by rw [eq _ ht,ut,hd,hs,hx,hy]⟩
  obtain ⟨V,R,j,U,h,_,eq⟩ := homogeneous_leaf ha hb vary loc src
  refine ⟨V,R,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy⟩,rfl⟩
    change x=X at hx
    change y=Y at hy
    obtain ⟨z,rfl⟩ := orbit_surj q z
    rw [hx,hy,eq]
    exact ⟨rfl,rfl⟩
  rintro ⟨x,y,z⟩ ⟨hx,hy⟩
  change x=V at hx
  change y=R at hy
  obtain ⟨z,rfl⟩ := orbit_surj w z
  obtain ⟨s,rfl⟩ := (Cone.action_bijective U h).2 z
  exact ⟨(X,Y,orbit q s),⟨rfl,rfl⟩,by rw [hx,hy]; exact eq s⟩

theorem necessity (ha : Twisted a) (hb : Twisted b) (loc : Local a b φ) (src : Complete φ X Y) :
    m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
      HEq w (if swap u then q⁻¹ else q) := by
  by_cases hv : Varying a
  · exact varying_labels ha hb hv loc src
  obtain ⟨μ,ma,mb⟩ := constant_pair ha hb hv loc src
  obtain ⟨e,lab⟩ := constant_labels ha hb hv loc src
  refine ⟨e,ma.1.trans mb.1.symm,?_⟩
  rcases lab with l|l
  · exact ⟨1,by norm_num,Cone.both ma mb (by norm_num),by norm_num [swap]; exact l⟩
  exact ⟨-1,by norm_num,Cone.both ma mb (by norm_num),by norm_num [swap]; exact l⟩

/-- The section is chosen in the source only. Its image, including
both axes, is proved to be another entire section. -/
theorem Preserves.whole (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (iso : Preserves a b φ) (src : Complete φ X Y) :
    ∃ V R, φ '' leaf q X Y = leaf w V R :=
  Throat.whole ha hb (iso.local_lifts fa fb ha hb) src

theorem classification (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (X Y : ℝ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Map q w, Complete φ X Y ∧ Preserves a b φ) ↔
      m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then q⁻¹ else q) := by
  constructor
  · rintro ⟨φ,src,h⟩
    exact necessity ha hb (h.local_lifts fa fb ha hb) src
  intro h
  obtain ⟨φ,iso⟩ := (Atlas.classification q w fa fb ha hb).mpr h
  have pres := ((Atlas.overlap_iff fa fb ha hb).mp iso).preserves fb hb
  exact ⟨φ.toOpenPartialHomeomorph,fun _ => trivial,fun x hx _ => pres x hx⟩

theorem global_existence (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (X Y : ℝ)
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b) :
    (∃ φ : Map q w, Complete φ X Y ∧ Preserves a b φ) ↔
    (∃ ψ : Spacetime q ≃ₜ Spacetime w, Atlas.Preserves a b q w ψ) :=
  (classification q w X Y fa fb ha hb).trans (Atlas.classification q w fa fb ha hb).symm

#print axioms whole
#print axioms necessity
#print axioms Preserves.whole
#print axioms classification
#print axioms global_existence
end PC3461.Throat
end
