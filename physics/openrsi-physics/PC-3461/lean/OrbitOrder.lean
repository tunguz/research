import OrbitRods

/- The finite order, unique deck label in the chosen rod order, and
the full lattice in the angular plane follow from the stabilizers. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Orbit
open LensTorus

variable {P Q : Rod} {n : ℕ} [NeZero n]

theorem card (hp : IsCoprime P.1 P.2) (hq : IsCoprime Q.1 Q.2)
    (hn : (det P Q).natAbs = n) : Nat.card (turns P Q).ker = n := by
  let K := (turns P Q).ker
  have inj := ((free_iff _).mp (free hp hq)).2
  have e (x : K) : ∃ t : ZMod n, ZMod.toAddCircle t = x.val.2 := by
    have h : n • x.val.2 = 0 := by
      rw [← hn]
      exact (torsion_iff hp _).mp ⟨x.val.1,x.property⟩
    obtain ⟨i,_,hi⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp h
    exact ⟨i,by simpa only [ZMod.toAddCircle_natCast,mul_one] using hi⟩
  choose f eq using e
  have bij : Function.Bijective f := by
    constructor
    · intro s t est
      exact inj ((eq s).symm.trans ((congrArg ZMod.toAddCircle est).trans (eq t)))
    intro z
    have h : (det P Q).natAbs • ZMod.toAddCircle z = 0 := by
      rw [hn,← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
    obtain ⟨y,hy⟩ := (torsion_iff hp _).mpr h
    let x : K := ⟨(y,ZMod.toAddCircle z),hy⟩
    exact ⟨x,ZMod.toAddCircle_injective n (eq x)⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,ZMod.card]

def periods (P Q : Rod) := ((turns P Q).comp LensLattice.reduce).ker

theorem lattice {q : (ZMod n)ˣ} (e : (turns P Q).ker = deck q) :
    periods P Q = LensLattice.lattice q := by
  rw [LensLattice.lattice,← e]
  rfl

theorem label (hp : IsCoprime P.1 P.2) (hq : IsCoprime Q.1 Q.2)
    (hn : (det P Q).natAbs = n) :
    ∃! q : (ZMod n)ˣ, (turns P Q).ker = deck q ∧ periods P Q = LensLattice.lattice q := by
  obtain ⟨q,e,uniq⟩ := (LensTorus.classify _ (card hp hq hn)).mp (free hp hq)
  exact ⟨q,⟨e,lattice e⟩,fun _ h => uniq _ h.1⟩

#print axioms card
#print axioms label
end PC3461.Orbit
end
