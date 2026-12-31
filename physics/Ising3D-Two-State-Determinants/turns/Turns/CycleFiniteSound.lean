import Turns.CycleFinitePacked
import Turns.CycleFiniteRecovery
import Turns.CycleFiniteLane

/-!
# Soundness of the integer test for cyclic ideal certificates

The packing recurrence evaluates a homogeneous polynomial without
any reduction modulo three. Its evaluation at one bounds every
coefficient. The final mask then proves divisibility by three.
-/
namespace Turns.CycleFinite
open Residue

noncomputable def Formula.check (w n : ℕ) (f : Formula) : Bool :=
  let u := f.pack w
  u.valid && Nat.blt u.j 25 && Nat.blt u.mass (2 ^ w) &&
    Nat.blt 1 w && maskCheck w n (u.value w)

noncomputable section

theorem Sound.prod {w : ℕ} {u v : Pack} {p q : Poly} (hu : Sound w u p)
    (hv : Sound w v q) : Sound w (prod u v) (p*q) := by
  intro h
  simp only [CycleFinite.prod, Bool.and_eq_true] at h
  obtain ⟨P,hp,ep,mp⟩ := hu h.1
  obtain ⟨Q,hq,eq,mq⟩ := hv h.2
  exact ⟨P*Q,hp.mul hq,by rw [Polynomial.eval_mul,ep,eq,value_prod],
    by rw [Polynomial.eval_mul,mp,mq]; rfl⟩

private theorem sound_atom (w v : ℕ) (e : Exp) :
    Sound w ⟨weight e, code e, v, v, true⟩ ((v : Poly) * term e) := by
  intro _
  refine ⟨_, Encoded.atom v e rfl, ?_, ?_⟩
  · simp only [Polynomial.eval_monomial, Pack.value, Nat.shiftLeft_eq, pow_mul]
  · simp

private theorem sound_one (w : ℕ) : Sound w (unitPack 1) 1 := by
  simpa [unitPack, weight, code, term] using sound_atom w 1 ⟨0,0,0,0,0,0⟩

theorem Sound.power {w : ℕ} {u : Pack} {p : Poly} (hu : Sound w u p) (k : ℕ) :
    Sound w (power u k) (p^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact sound_one w
  | succ k ih =>
    rw [pow_succ']
    exact hu.prod ih

private theorem sound_singleton (w j v : ℕ) : Sound w (singleton j v) (atomPoly j v) := by
  intro h
  simp only [singleton, beq_iff_eq] at h
  have hs := sound_atom w (mult v) (decode j (key v)) rfl
  rw [code_decode, h] at hs
  exact hs

private theorem sound_batch (w j k v : ℕ) :
    Sound w (packBatch w j k v) (batchPoly j k v) := by
  induction k generalizing v with
  | zero => exact sound_singleton w j v
  | succ k ih =>
    rw [batchPoly]
    exact (sound_singleton w j v).merge (ih _)

theorem Data.sound (w j : ℕ) (d : Data) : Sound w (d.pack w j) (d.poly j) := by
  induction d with
  | batch k v => exact sound_batch w j k v
  | sum l r hl hr => exact hl.merge hr

theorem Formula.sound (w : ℕ) (f : Formula) : Sound w (f.pack w) f.poly := by
  induction f with
  | lit v e => exact sound_atom w v e
  | zero j =>
    intro _
    exact ⟨0, Encoded.zero, by simp [Formula.pack, Pack.value], by simp [Formula.pack]⟩
  | data j d => exact d.sound w j
  | plus l r hl hr => exact hl.merge hr
  | times l r hl hr => exact hl.prod hr
  | powerOf p k hp => exact hp.power k

/-- Accepted integer computations imply a polynomial identity in characteristic three. -/
theorem Formula.check_ok (w n : ℕ) (f : Formula) (h : f.check w n = true) : f.poly = 0 := by
  simp only [Formula.check, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hv,hj⟩,hm⟩,hw⟩,hmask⟩ := h
  obtain ⟨P,hP,he,hmass⟩ := f.sound w hv
  rw [← hmass] at hm
  rw [← he] at hmask
  exact hP.vanish (by omega) (three_dvd_of_mask (by omega)
    (fun i => lt_of_le_of_lt (coeff_le_eval_one _ _) hm) hmask)

end
end Turns.CycleFinite
