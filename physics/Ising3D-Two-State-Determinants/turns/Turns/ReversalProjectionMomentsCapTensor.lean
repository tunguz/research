import Turns.ReversalProjectionMomentsCap

/-! # Applying the Laurent shift bound to the full tensor -/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Input.Formula RepeatDegree Finset

variable {R : Type*} [CommRing R] {n : ℕ}

def val (x : R) : PowerSeries (A R) := C (C (C x))

/-- Three markers from the inside out are explicit a₀ powers, moment
order and total explicit degree. The implicit moment order will be added
to the total at the summation step. -/
def family (M B ρ ℓ p E q : R) : Input (PowerSeries (A R)) :=
  ⟨C (C X) * X, val M, val B, val ρ * X, val ℓ * X, val p, val q, val E⟩

theorem at_base (M B ρ ℓ p E q : R) :
    AtBase (family M B ρ ℓ p E q) (C M) (C B) := by
  constructor <;> simp [family, val]

theorem valid_phase (e : Exponents) {a : PowerSeries (A R)}
    (h : ∀ n, Cap n (coeff n a)) :
    Valid (φ (A R) (AddMonoidAlgebra.single e a)) := by
  apply Valid.C
  intro n i
  rw [coeff_lift, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact h n
  · rw [map_zero]; exact Cap.zero

theorem valid_x (x : R) : Valid (Input.Formula.scalar (φ (A R)) (val x)) := by
  apply valid_phase
  intro n
  rw [val, coeff_C]
  split
  · exact Cap.C (Upper.const _)
  · exact Cap.zero

theorem valid_once (a : R⟦X⟧) (ha : Upper 1 a) :
    Valid (Input.Formula.scalar (φ (A R)) (C (C a) * X)) := by
  apply valid_phase
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero]
    exact Cap.zero
  | succ n =>
    rw [coeff_succ_mul_X, coeff_C]
    split
    · exact Cap.C (ha.mono (by omega))
    · exact Cap.zero

theorem valid_V (i : Fin 3) : Valid (φ (A R) (V i)) := by
  apply valid_phase
  intro n
  rw [coeff_one]; split
  · exact Cap.one
  · exact Cap.zero

theorem valid_W (i : Fin 3) : Valid (φ (A R) (W i)) := by
  apply valid_phase
  intro n
  rw [coeff_one]; split
  · exact Cap.one
  · exact Cap.zero

variable (M B ρ ℓ p E q : R)

theorem valid_family : Valid (graded (family M B ρ ℓ p E q)) := by
  let d := family M B ρ ℓ p E q
  let ψ := φ (A R)
  let u := Input.Formula.scalar ψ
  have ha : Valid (u d.a₀) := valid_once _ Upper.x
  have hr : Valid (u d.ρ) := valid_once _ (Upper.const _)
  have hl : Valid (u d.ℓ) := valid_once _ (Upper.const _)
  have hm : Valid (u d.M) := valid_x _
  have hb : Valid (u d.B) := valid_x _
  have he : Valid (u d.E) := valid_x _
  have hp : Valid (u d.p) := valid_x _
  have hq : Valid (u d.q) := valid_x _
  have h₂ : Valid (2 : Double (A R)) := by rw [← one_add_one_eq_two]; exact Valid.one.add Valid.one
  have ht : Valid (C X : Double (A R)) := Valid.C Graded.X
  have hw (j : Fin 3) : Valid (ψ (d.w j)) := by
    rw [Input.w, map_sub, scalar_const, map_add, map_one]
    exact (Valid.one.add ha).sub (valid_V _)
  have hs (j : Fin 3) : Valid (ψ (d.S j)) := by
    rw [Input.S, map_mul, map_pow, map_sub, scalar_const, map_ofNat]
    exact (((hw j).sub h₂).pow 2).mul (valid_W j)
  have hpair (j k : Fin 3) : Valid (ψ (d.pair j k)) := by
    rw [Input.pair, map_mul, map_pow, map_sub, map_mul]
    exact (((hw j).sub (hw k)).pow 2).mul ((valid_W j).mul (valid_W k))
  have hL (j : Fin 3) : Valid (L d ψ X j) := by
    simp only [L, map_sub, map_mul, scalar_const, map_pow]
    exact Valid.one.add (Valid.X.mul ((hr.mul (hm.pow 2)).sub (hm.mul (hw j))))
  have hH (j : Fin 3) : Valid (H d ψ X (C X) j) := by
    simp only [H, map_sub, map_mul, scalar_const, map_add, map_ofNat]
    exact (hL j).add (Valid.X.mul (((((hp.add ((h₂.mul hr).mul he)).mul (hs j)).sub
      (h₂.mul hp))).mul ht))
  have hF (j : Fin 3) : Valid (F d ψ X (C X) j) := by
    simp only [F, map_sub, map_mul, scalar_const, map_add, map_ofNat]
    exact ((hL j).add (Valid.X.mul ((hb.mul (hw j)).add hl))).add
      (Valid.X.mul (((((hp.add hq).add (hr.mul he)).mul (hs j)).sub
        ((h₂.mul hp).add (h₂.mul hq))).mul ht))
  have hd (j k : Fin 3) : Valid (pairTerm d ψ X (C X) j k) := by
    simp only [pairTerm, map_mul, scalar_const, map_pow, map_sub, map_one]
    exact (Valid.X.pow 2).mul (((he.mul ((Valid.one.sub ha).pow 2)).mul (hpair j k)).mul ht)
  have hδ (i j k : Fin 3) : Valid (delta d ψ X (C X) i j k) :=
    ((((hH i).sub (hF i)).mul (hF j)).mul (hF k)).sub ((hd i j).mul (hF k))
  exact (((((hF 0).mul (hF 1)).mul (hF 2)).add (hδ 0 1 2)).add (hδ 1 2 0)).add (hδ 2 0 1)

end Turns.Reversal.ProjectionMoments.Pole.Explicit
