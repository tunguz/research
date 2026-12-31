import Turns.ReversalMixedWalk
import Turns.ReversalMixedForms

/-! Evaluating the invariant recurrence along a ring map. -/
namespace Turns.ReversalMixed.Walks
variable {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S)
def mapVec (x : Vec R) : Vec S := ⟨ι x.t,ι x.x,ι x.y,ι x.z,ι x.u,ι x.v,ι x.w,ι x.q⟩
def mapInputs (p : Inputs R) : Inputs S :=
  ⟨ι p.a,ι p.b,ι p.c,ι p.d,ι p.e,ι p.f,ι p.g,ι p.h,ι p.i⟩

lemma map_params (j : Bool) (x y z : R) :
    mapInputs ι (params j x y z) = params j (ι x) (ι y) (ι z) := by
  cases j <;> simp [mapInputs,params,map_ofNat]

lemma map_next (p : Inputs R) (n : ℕ) (a b c d e f : Vec R) :
    mapVec ι (next p n a b c d e f) =
      next (mapInputs ι p) n (mapVec ι a) (mapVec ι b) (mapVec ι c) (mapVec ι d)
        (mapVec ι e) (mapVec ι f) := by
  have h (a b c d e f : Vec R) :
      mapVec ι (join p a b c d e f) =
        join (mapInputs ι p) (mapVec ι a) (mapVec ι b) (mapVec ι c) (mapVec ι d)
          (mapVec ι e) (mapVec ι f) := by
    simp only [mapVec,join,straight,turn,back,plus,mapInputs,map_mul,map_add,map_sub,map_neg]
  unfold next
  split <;> apply h

lemma map_suffix (p : Inputs R) (n m i : ℕ) :
    mapVec ι (suffix p n m i) = suffix (mapInputs ι p) n m i := by
  induction n generalizing m i with
  | zero =>
    rw [suffix,suffix]
    split
    · rw [map_next]
      simp [mapVec,one, zero]
    · simp [mapVec,zero]
  | succ n ih =>
    rw [suffix,suffix]
    split
    · simp [mapVec,zero]
    · simp only [map_next, ih]

lemma map_row (j : Bool) (n : ℕ) (K r l : R) :
    ι (row j n K r l) = row j n (ι K) (ι r) (ι l) := by
  have h (p : Inputs R) (x : Vec R) : ι (close p x) = close (mapInputs ι p) (mapVec ι x) := by
    simp only [close,mapInputs,mapVec,map_add,map_mul]
  simp only [row,h,root,map_suffix,map_params]

end Turns.ReversalMixed.Walks
