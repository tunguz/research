import Turns.ReversalProjectionMomentsCost
import Turns.ReversalProjectionMomentsRegroup

/-!
# Symmetry and the signed sum for every coefficient of the quotient logarithm

Cyclic symmetry acts by a ring automorphism, first on the Laurent phases,
then on the inner and outer coefficient rings. Its invariance is proved
on the displayed quotient itself and transported through the formal logarithm.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments

open PowerSeries
variable {R : Type*} [CommRing R]

def rotation : Exponents ≃+ Exponents where
  toEquiv := rotate.symm
  map_add' _ _ := rfl

def rot (R : Type*) [CommRing R] : Phases R →+* Phases R :=
  (AddMonoidAlgebra.domCongr R R rotation).toRingEquiv.toRingHom

theorem rot_coeff (F : Phases R) (e : Exponents) :
    (rot R F).coeff e = F.coeff (rotate e) :=
  AddMonoidAlgebra.coeff_domCongr (R := R) rotation F e

theorem rot_single (e : Exponents) (r : R) :
    rot R (AddMonoidAlgebra.single e r) = AddMonoidAlgebra.single (rotation e) r := by
  ext d
  rw [rot_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [show (e = rotate d) ↔ (rotation e = d) from
    rotation.toEquiv.eq_symm_apply]

theorem rot_const (x : R) : rot R (const x) = const x := by
  rw [const, rot_single, map_zero]

theorem rot_V (i : Fin 3) : rot R (V i) = V (i+1) := by
  rw [V, rot_single, V]
  fin_cases i <;> rfl

theorem rot_W (i : Fin 3) : rot R (W i) = W (i+1) := by
  rw [W, rot_single, W, map_neg]
  fin_cases i <;> rfl

def perm (R : Type*) [CommRing R] : Double R →+* Double R :=
  PowerSeries.map (PowerSeries.map (rot R))

namespace Input
variable (D : Input R)

theorem rot_w (i : Fin 3) : rot R (D.w i) = D.w (i+1) := by
  rw [w, map_sub, rot_const, rot_V]
  rfl

theorem rot_S (i : Fin 3) : rot R (D.S i) = D.S (i+1) := by
  simp only [S, map_mul, map_pow, map_sub, rot_const, rot_w, rot_W]

theorem rot_pair (i j : Fin 3) : rot R (D.pair i j) = D.pair (i+1) (j+1) := by
  simp only [pair, map_mul, map_pow, map_sub, rot_w, rot_W]

theorem perm_L (i : Fin 3) : perm R (D.L i) = D.L (i+1) := by
  simp only [L, perm, zeroTerm, map_add, map_one, map_mul, map_X, map_C, map_sub,
    rot_const, rot_w]

theorem perm_firstTerm (t : Phases R) :
    perm R (firstTerm t) = firstTerm (rot R t) := by
  simp only [perm, firstTerm, map_mul, map_X, map_C]

theorem perm_zeroTerm (t : Phases R) :
    perm R (zeroTerm t) = zeroTerm (rot R t) := by
  simp only [perm, zeroTerm, map_C]

theorem permX : perm R X = X := map_X _

theorem perm_H (i : Fin 3) : perm R (D.H i) = D.H (i+1) := by
  simp only [H, map_add, perm_L, map_mul, permX, perm_firstTerm, map_sub,
    rot_const, rot_S]

theorem perm_F (i : Fin 3) : perm R (D.F i) = D.F (i+1) := by
  simp only [F, map_add, perm_L, map_mul, permX, perm_firstTerm, perm_zeroTerm, map_sub,
    rot_const, rot_S, rot_w]

theorem perm_delta (i j k : Fin 3) :
    perm R (D.delta i j k) = D.delta (i+1) (j+1) (k+1) := by
  simp only [delta, map_sub, map_mul, perm_H, perm_F, map_pow, permX, perm_firstTerm,
    rot_const, rot_pair]

theorem perm_quotient : perm R D.quotient = D.quotient := by
  simp only [quotient, map_add, map_mul, perm_F, perm_delta,
    show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl]
  ring

variable [Algebra ℚ R]

theorem perm_log : perm R (logOf D.quotient) = logOf D.quotient := by
  have hs : HasSubst (D.quotient - 1) :=
    .of_constantCoeff_zero' (by simp [D.quotient_constant])
  rw [logOf_eq]
  change MvPowerSeries.map (PowerSeries.map (rot R)) _ = _
  rw [map_subst hs, map_log]
  change subst (perm R (D.quotient - 1)) _ = _
  rw [map_sub, map_one, D.perm_quotient]

theorem cyclic_log (y n : ℕ) :
    Symm (coeff n (coeff y (logOf D.quotient))) := by
  intro e
  have h := congrArg (fun f => coeff n (coeff y f)) D.perm_log
  simp only [perm, coeff_map] at h
  rw [← rot_coeff, h]

theorem log_tensor {S : Type*} [CommRing S] (f : S⟦X⟧ →+* R)
    {x : R} (hx : x * f X = 1) (t : ℤ → R) (ht : ∀ j, Spatial x j (t j)) (y n : ℕ) :
    let P := coeff n (coeff y (logOf D.quotient))
    let J := active (f ∘ omegaSeries S) (f ∘ xi S) P
    project P t t t = J 0 + 6 * J 1 + 12 * J 2 + 8 * J 3 := by
  simpa [active] using spatial_tensor (D.cyclic_log y n) f hx t ht

end Input
end Turns.Reversal.ProjectionMoments
