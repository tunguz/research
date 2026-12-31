import Turns.ReversalMomentResidueActive
import Turns.ReversalRepeatDegreeTranspose

/-!
# Cyclic symmetry at fixed parameter degree

The Laurent group algebra remembers the three axes individually.
Rotation commutes with the full logarithm before any projection.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open AddMonoidAlgebra (single)
open PowerSeries LastPole.Tensor

def cycle : Ix →+ Ix where
  toFun i := (i.1,i.2.1,i.2.2.2.2,i.2.2.1,i.2.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def shift : Fin 3 → Fin 3 := ![1,2,0]

variable {K : Type*} [CommRing K]

def rotate (K : Type*) [CommRing K] : Ph K →+* Ph K :=
  AddMonoidAlgebra.mapDomainRingHom K cycle

theorem rotate_single (i : Ix) (a : K) : rotate K (single i a) = single (cycle i) a :=
  AddMonoidAlgebra.mapDomain_single

theorem rotate_v (i : Ix) : PowerSeries.map (rotate K) (v i) = v (cycle i) := by
  rw [v,map_C,rotate_single,v]

theorem rotate_scalar (a : K) : PowerSeries.map (rotate K) (scalar a) = scalar a := by
  rw [scalar,map_mul,map_C,rotate_single,map_zero,map_X]

theorem cycle_axis (i : Fin 3) : cycle (axis i) = axis (shift i) := by
  fin_cases i <;> rfl

private theorem rotate_numerator (h u d : Fin 3 → K) (e δ : K) :
    numerator (h ∘ shift) (u ∘ shift) (d ∘ shift) e δ = numerator h u d e δ := by
  simp [numerator,core,shift]
  ring

private theorem map_numerator {R : Type*} [CommRing R] (φ : K →+* R)
    (h u d : Fin 3 → K) (e δ : K) :
    φ (numerator h u d e δ) = numerator (φ ∘ h) (φ ∘ u) (φ ∘ d) (φ e) (φ δ) := by
  simp only [numerator,core,Function.comp_apply,map_mul,map_sub,map_add,map_ofNat,map_pow]

theorem rotate_symbol (x j q p e g b : K) :
    PowerSeries.map (rotate K) (symbol x j q p e g b) = symbol x j q p e g b := by
  let φ := PowerSeries.map (rotate K)
  have hD (i : Fin 3) : φ (D i) = D (shift i) := by rw [D,show φ = _ from rfl,rotate_v,cycle_axis,D]
  have hInv (i : Fin 3) : φ (invD i) = invD (shift i) := by
    rw [invD,show φ = _ from rfl,rotate_v,map_neg,cycle_axis,invD]
  have hτ : φ τ = τ := by rw [τ,show φ = _ from rfl,rotate_v]; rfl
  have hw : φ w = w := by rw [w,show φ = _ from rfl,rotate_v]; rfl
  have hi : φ (invD 0 * invD 1 * invD 2) = invD 0*invD 1*invD 2 := by
    rw [map_mul,map_mul,hInv,hInv,hInv]
    change invD 1 * invD 2 * invD 0 = (invD 0*invD 1*invD 2 : S K)
    ac_rfl
  change φ (symbol x j q p e g b) = _
  unfold symbol
  rw [map_mul, hi, map_numerator]
  conv_rhs => rw [← rotate_numerator]
  have hs (a : K) : φ (scalar a) = scalar a := rotate_scalar a
  simp only [Function.comp_def,Hn,Un,Dx,Wn,Δ,map_mul,map_one,map_add,map_sub,map_pow,
    map_ofNat,hs,hw,hτ,hD]

theorem rotate_log [Algebra ℚ K] (x j q p e g b : K) (m : ℕ) :
    rotate K (coeff m (logOf (symbol x j q p e g b))) =
      coeff m (logOf (symbol x j q p e g b)) := by
  rw [← PowerSeries.coeff_map, ← RepeatDegree.log_map _ _ (symbol_const _ _ _ _ _ _ _),
    rotate_symbol]

theorem project_cycle (i : Ix) (a : K) : project (single (cycle i) a) = project (single i a) := by
  rw [project_single,project_single]
  change _ * (_ * axisLaurent _ i.2.2.2.2 * axisLaurent _ i.2.2.1 * axisLaurent _ i.2.2.2.1) = _
  ac_rfl

theorem rep_rotate (p : Ix → Prop) [DecidablePred p] (k d : ℕ) (F : Ph K) :
    representative p k d (rotate K F) = representative (fun i => p (cycle i)) k d F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | single i a => rw [rotate_single,representative_single,representative_single,project_cycle]; rfl

end Turns.ReversalMoment.Cone
