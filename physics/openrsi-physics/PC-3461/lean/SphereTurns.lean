import SphereCover
import OrbitModel

/- For the label q the effective torus has primitive collapsing
vectors (n,−q) and (0,1). The map from the covering torus has
precisely the prescribed cyclic kernel. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Spherical

open LensTorus Orbit Global

variable {n : ℕ} [NeZero n] (q : (ZMod n)ˣ)

def P : Rod := (n,-(q.val.val:ℤ))
def Q : Rod := (0,1)
def wind := turns (P q) Q

omit [NeZero n] in
theorem coprime : IsCoprime (P q).1 (P q).2 ∧ IsCoprime Q.1 Q.2 :=
  ⟨(ZMod.val_coe_unit_coprime q).symm.isCoprime.neg_right,⟨0,1,by simp [Q]⟩⟩

theorem determinant : det (P q) Q = (n:ℤ) := by simp [det,P,Q]

theorem surj : Function.Surjective (wind q) :=
  onto (by rw [determinant]; exact_mod_cast NeZero.ne n)

omit [NeZero n] in
theorem formula (t : Torus) :
    wind q t = (n • t.1, t.2 - q.val.val • t.1) := by
  change ((n:ℤ) • t.1+(0:ℤ) • t.2,-(q.val.val:ℤ) • t.1+(1:ℤ) • t.2) = _
  rw [neg_smul,natCast_zsmul,natCast_zsmul,zero_smul,one_smul,add_zero,add_comm,sub_eq_add_neg]

theorem kernel : (wind q).ker = deck q := by
  ext ⟨x,y⟩
  have eq : (x,y) ∈ (wind q).ker ↔ n • x = 0 ∧ y = q.val.val • x := by
    rw [AddMonoidHom.mem_ker,formula]
    simp [Prod.mk_eq_zero,sub_eq_zero]
  rw [eq]
  constructor
  · rintro ⟨hx,rfl⟩
    obtain ⟨i,_,hi⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp hx
    have e : ZMod.toAddCircle (i : ZMod n) = x := by
      simpa only [ZMod.toAddCircle_natCast,mul_one] using hi
    refine ⟨((i : ZMod n),(i : ZMod n)*q.val),rfl,Prod.ext e ?_⟩
    change ZMod.toAddCircle ((i : ZMod n)*q.val) = q.val.val • x
    rw [← e,← map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  rintro ⟨⟨s,t⟩,ht,he⟩
  change t = s*q.val at ht
  change (ZMod.toAddCircle s,ZMod.toAddCircle t) = (x,y) at he
  rw [← (Prod.mk.inj he).1,← (Prod.mk.inj he).2,ht,← map_nsmul,← map_nsmul,
    nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_mul,map_zero,mul_comm]
  exact ⟨rfl,rfl⟩

theorem hausdorff : T2Space (Horizon q) := by infer_instance

#print axioms determinant
#print axioms kernel
#print axioms hausdorff
end PC3461.Spherical
end
