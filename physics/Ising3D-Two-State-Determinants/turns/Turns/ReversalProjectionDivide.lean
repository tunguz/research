import Turns.ReversalProjectionInitial
import Turns.ReversalDecayUltra

/-!
# Isolating the three reciprocal residues

This is a coefficientwise argument in the parameters. The parameter order
and all denominator powers are unrestricted. The variable X in each
inner power series denotes Y from the paper. A common power of X can
first clear a Laurent shift when needed. The expressions below apply to
the logarithm after a common denominator clearing or directly to its
Euler derivative.
-/
noncomputable section
namespace Turns.Projection
open scoped PowerSeries Polynomial
open Polynomial Turns.Decay Turns.Decay.PoleGroup

variable {R k : Type*} [CommRing R] [Nontrivial R] [Field k]
  (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a) {ξ : k} (hξ : ξ ≠ 0)
  {M B : R} {j₀ j₁ j₂ j₃ z : R⟦X⟧}

/-- Cleared denominator conditions at a single parameter monomial. -/
structure Sector (M B : R) (j₀ j₁ j₂ j₃ : R⟦X⟧) : Prop where
  zero : ∃ n : ℕ, Regular (X^n) j₀
  one : ∃ n a : ℕ, Regular (X^n * PoleGroup.factor M^a) j₁
  two : ∃ n a b : ℕ, Regular (X^n * PoleGroup.factor (M-B)^a * PoleGroup.factor (M+B)^b) j₂
  three : ∃ n a b : ℕ, Regular (X^n * PoleGroup.factor (M-B)^a * PoleGroup.factor (M+2*B)^b) j₃

def total (j₀ j₁ j₂ j₃ : R⟦X⟧) := j₀ + 6*j₁ + 12*j₂ + 8*j₃

private theorem part_total (G : PoleGroup R) (h₀ : j₀ ∈ G.split.right)
    (h₁ : j₁ ∈ G.split.ambient) (h₂ : j₂ ∈ G.split.ambient) (h₃ : j₃ ∈ G.split.ambient) :
    G.split.part (total j₀ j₁ j₂ j₃) =
       6*G.split.part j₁ + 12*G.split.part j₂ + 8*G.split.part j₃ := by
  obtain ⟨ha,ha'⟩ := G.split.part_mem h₁
  obtain ⟨hb,hb'⟩ := G.split.part_mem h₂
  obtain ⟨hc,hc'⟩ := G.split.part_mem h₃
  apply G.part_of_split
  · simpa only [nsmul_eq_mul,Nat.cast_ofNat] using G.split.left.add_mem
      (G.split.left.add_mem (G.split.left.nsmul_mem ha 6)
        (G.split.left.nsmul_mem hb 12)) (G.split.left.nsmul_mem hc 8)
  · have he := G.split.right.add_mem
      (G.split.right.add_mem (G.split.right.add_mem h₀ (G.split.right.nsmul_mem ha' 6))
      (G.split.right.nsmul_mem hb' 12)) (G.split.right.nsmul_mem hc' 8)
    simp only [nsmul_eq_mul,Nat.cast_ofNat] at he
    convert he using 1
    unfold total
    ring

theorem Sector.mem₀ (h : Sector M B j₀ j₁ j₂ j₃) :
    j₀ ∈ (ofResidue ρ hρ hξ).split.right := by
  obtain ⟨n,hn⟩ := h.zero
  exact (ofResidue ρ hρ hξ).right_iff.mpr ⟨_,Submonoid.pow_mem _ (X_away ρ hρ hξ) n,hn⟩

theorem Sector.mem₁ (h : Sector M B j₀ j₁ j₂ j₃) (ha : ρ M ≠ ξ) :
    j₁ ∈ (ofResidue ρ hρ hξ).split.right := by
  obtain ⟨n,a,hn⟩ := h.one
  let G := ofResidue ρ hρ hξ
  exact G.right_iff.mpr ⟨_,G.away.mul_mem (G.away.pow_mem (X_away ρ hρ hξ) n)
    (G.away.pow_mem (factor_away ρ hρ hξ ha) a),hn⟩

private theorem mem_right {f : R⟦X⟧} {a b : R} (ha : ρ a ≠ ξ) (hb : ρ b ≠ ξ)
    (h : ∃ n i j : ℕ, Regular (X^n * PoleGroup.factor a^i * PoleGroup.factor b^j) f) :
    f ∈ (ofResidue ρ hρ hξ).split.right := by
  obtain ⟨n,i,j,hn⟩ := h
  let G := ofResidue ρ hρ hξ
  exact G.right_iff.mpr ⟨_,G.away.mul_mem (G.away.mul_mem (G.away.pow_mem (X_away ρ hρ hξ) n)
    (G.away.pow_mem (factor_away ρ hρ hξ ha) i))
    (G.away.pow_mem (factor_away ρ hρ hξ hb) j),hn⟩

private theorem contains (G : PoleGroup R) (D : R[X]) :
    (∃ A ∈ G.pole, ∃ B ∈ G.away, D = A*B) →
    ∀ f, Regular D f → f ∈ G.split.ambient := by
  rintro ⟨A,hA,B,hB,rfl⟩ f hf
  exact G.ambient_iff.mpr ⟨_,hA,_,hB,hf⟩

private theorem attach_factor {D : R[X]} (a : R) (n : ℕ)
    (h : ∃ A ∈ (ofResidue ρ hρ hξ).pole, ∃ B ∈ (ofResidue ρ hρ hξ).away, D = A*B) :
    ∃ A ∈ (ofResidue ρ hρ hξ).pole, ∃ B ∈ (ofResidue ρ hρ hξ).away,
      D * PoleGroup.factor a ^ n = A*B := by
  obtain ⟨A,hA,B,hB,rfl⟩ := h
  let G := ofResidue ρ hρ hξ
  by_cases ha : ρ a = ξ
  · exact ⟨_,G.pole.mul_mem hA (G.pole.pow_mem (factor_mem ρ hρ hξ ha) n),
      _,hB,mul_right_comm _ _ _⟩
  · exact ⟨_,hA,_,G.away.mul_mem hB (G.away.pow_mem (factor_away ρ hρ hξ ha) n),
      mul_assoc _ _ _⟩

private theorem base_block (n : ℕ) :
    ∃ A ∈ (ofResidue ρ hρ hξ).pole, ∃ B ∈ (ofResidue ρ hρ hξ).away, X^n = A*B := by
  let G := ofResidue ρ hρ hξ
  exact ⟨_,G.pole.one_mem,_,G.away.pow_mem (X_away ρ hρ hξ) n,(one_mul _).symm⟩

theorem Sector.ambient (h : Sector M B j₀ j₁ j₂ j₃) :
    j₁ ∈ (ofResidue ρ hρ hξ).split.ambient ∧
    j₂ ∈ (ofResidue ρ hρ hξ).split.ambient ∧
    j₃ ∈ (ofResidue ρ hρ hξ).split.ambient := by
  obtain ⟨n,a,h₁⟩ := h.one
  obtain ⟨m,b,c,h₂⟩ := h.two
  obtain ⟨t,d,e,h₃⟩ := h.three
  exact ⟨contains _ _ (attach_factor ρ hρ hξ M a (base_block ρ hρ hξ n)) _ h₁,
    contains _ _ (attach_factor ρ hρ hξ (M+B) c (attach_factor ρ hρ hξ (M-B) b
      (base_block ρ hρ hξ m))) _ h₂,
    contains _ _ (attach_factor ρ hρ hξ (M+2*B) e (attach_factor ρ hρ hξ (M-B) d
      (base_block ρ hρ hξ t))) _ h₃⟩

theorem Sector.total_projection (h : Sector M B j₀ j₁ j₂ j₃) :
    let P := (ofResidue ρ hρ hξ).split.part
    P (total j₀ j₁ j₂ j₃) = 6*P j₁ + 12*P j₂ + 8*P j₃ := by
  obtain ⟨ha,hb,hc⟩ := h.ambient ρ hρ hξ
  exact part_total _ (h.mem₀ ρ hρ hξ) ha hb hc

theorem part_away (G : PoleGroup R) {a : R⟦X⟧} (ha : a ∈ G.split.right) :
    G.split.part a = 0 := G.part_of_split (G.split.left.zero_mem) (by simpa using ha)


variable [CharP k 3]

omit [Nontrivial R] in
theorem third_residue (M B : R) : ρ (M+2*B) = ρ M - ρ B := by
  rw [map_add,map_mul,map_ofNat]
  have h : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  linear_combination (ρ B)*h

private theorem Sector.third_away (h : Sector M B j₀ j₁ j₂ j₃) (ha : ρ M - ρ B ≠ ξ) :
    j₃ ∈ (ofResidue ρ hρ hξ).split.right := by
  apply mem_right ρ hρ hξ _ _ h.three
  · rwa [map_sub]
  · rwa [third_residue]

theorem Sector.isolate_first (h : Sector M B j₀ j₁ j₂ j₃) (hb : ρ B ≠ 0)
    (ha : ρ M ≠ 0) :
    let P := (ofResidue ρ hρ ha).split.part
    P (total j₀ j₁ j₂ j₃) = 6*P j₁ := by
  have hn : ρ M - ρ B ≠ ρ M := by simp [hb]
  have hp : ρ M + ρ B ≠ ρ M := by simp [hb]
  have h₂ := mem_right ρ hρ ha (by rwa [map_sub]) (by rwa [map_add]) h.two
  have h₃ := h.third_away ρ hρ ha hn
  dsimp only
  rw [h.total_projection ρ hρ ha,part_away _ h₂,part_away _ h₃,mul_zero,mul_zero,
    add_zero,add_zero]

theorem Sector.isolate_second (h : Sector M B j₀ j₁ j₂ j₃) (hb : ρ B ≠ 0)
    (ha : ρ M + ρ B ≠ 0) :
    let P := (ofResidue ρ hρ ha).split.part
    P (total j₀ j₁ j₂ j₃) = 12*P j₂ := by
  have hp : ρ M ≠ ρ M + ρ B := by simp [hb]
  have h₁ := h.mem₁ ρ hρ ha hp
  have h₃ := h.third_away ρ hρ ha (slopes hb)
  dsimp only
  rw [h.total_projection ρ hρ ha,part_away _ h₁,part_away _ h₃,mul_zero,mul_zero,
    zero_add,add_zero]

omit [CharP k 3] in
theorem Sector.isolate_common (h : Sector M B j₀ j₁ j₂ j₃) (hb : ρ B ≠ 0)
    (ha : ρ M - ρ B ≠ 0) :
    let P := (ofResidue ρ hρ ha).split.part
    P (total j₀ j₁ j₂ j₃) = 12*P j₂ + 8*P j₃ := by
  have hp : ρ M ≠ ρ M - ρ B := Ne.symm (by simp [hb])
  have h₁ := h.mem₁ ρ hρ ha hp
  dsimp only
  rw [h.total_projection ρ hρ ha,part_away _ h₁,mul_zero,zero_add]


omit [CharP k 3] in
theorem part_neg_six (G : PoleGroup R) (hz : z ∈ G.split.ambient) :
    G.split.part (-6*z) = -6*G.split.part z := by
  obtain ⟨hl,hr⟩ := G.split.part_mem hz
  apply G.part_of_split
  · simpa only [nsmul_eq_mul,Nat.cast_ofNat,neg_mul] using
      G.split.left.neg_mem (G.split.left.nsmul_mem hl 6)
  · rw [← mul_sub]
    simpa only [nsmul_eq_mul,Nat.cast_ofNat,neg_mul] using
      G.split.right.neg_mem (G.split.right.nsmul_mem hr 6)

/-- The second summand in the divided equation is represented by an
integral power series w. No division by 3 takes place in R. -/
theorem Sector.divided (h : Sector M B j₀ j₁ j₂ j₃)
    (hb : ρ B ≠ 0) (ha : ρ M - ρ B ≠ 0)
    (hz : z ∈ (ofResidue ρ hρ ha).split.ambient)
    (hdiv : -6*z = total j₀ j₁ j₂ j₃) :
    let P := (ofResidue ρ hρ ha).split.part
    ∃ w : R⟦X⟧, w ∈ (ofResidue ρ hρ ha).split.left ∧
      3*w = -4*P j₃ ∧ P z = -2*P j₂ + w := by
  let G := ofResidue ρ hρ ha
  have he : -6 * G.split.part z = 12 * G.split.part j₂ + 8 * G.split.part j₃ := by
    rw [← part_neg_six G hz,hdiv]
    exact h.isolate_common ρ hρ hb ha
  refine ⟨G.split.part z + 2*G.split.part j₂,?_,?_,?_⟩
  · have hl := (G.split.part_mem (h.ambient ρ hρ ha).2.1).1
    exact G.split.left.add_mem (G.split.part_mem hz).1 (by
      rw [two_mul]; exact G.split.left.add_mem hl hl)
  · have h2 : IsUnit (2 : R⟦X⟧) := by
      simpa only [map_ofNat] using (hρ 2 (by rw [map_ofNat]; exact two_ne)).map PowerSeries.C
    apply h2.mul_right_cancel
    dsimp only [G] at *
    linear_combination -he
  · dsimp only [G]
    ring

end Turns.Projection
