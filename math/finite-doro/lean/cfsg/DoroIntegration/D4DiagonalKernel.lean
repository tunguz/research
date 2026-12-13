import DoroIntegration.D4DiagonalCoroot

/-! # The diagonal outer group in split D₄

Twice the inverse Cartan matrix is integral. Likewise, on vectors with
three equal outer coordinates, the inverse Cartan matrix is integral.
The former lifts squares, the latter lifts norms for the diagram rotation.
Consequently the diagonal kernel has exponent dividing two and the
rotation fixes only its identity.
-/

namespace Doro.D4

variable {F : Type*} [Field F] {a : MulAut (Projective F)}

private theorem square_scalars (d : Node → Fˣ) (n : Node) :
    corootScalars ((d .central)^4 * (d .a * d .b * d .c)^2)
      ((d .central)^2 * (d .a)^2 * d .b * d .c)
      ((d .central)^2 * d .a * (d .b)^2 * d .c)
      ((d .central)^2 * d .a * d .b * (d .c)^2) n = d n * d n := by
  apply Additive.ofMul.injective
  cases n <;> simp only [corootScalars,ofMul_mul,ofMul_inv,ofMul_pow] <;> abel

private theorem norm_scalars (d : Node → Fˣ) (n : Node) :
    let t := (d .central)^3 * (d .a * d .b * d .c)^2
    corootScalars ((d .central)^6 * (d .a * d .b * d .c)^3) t t t n =
      d n.rotate.rotate.rotate * d n.rotate.rotate * d n.rotate := by
  dsimp only
  apply Additive.ofMul.injective
  cases n <;> simp only [corootScalars,Node.rotate,ofMul_mul,ofMul_inv,
    ofMul_pow] <;> abel

theorem PairedToral.square_inner (ha : PairedToral a) :
    a * a ∈ (MulAut.conj : Projective F →* _).range := by
  obtain ⟨d,hd⟩ := ha
  apply inner_of_coroot_scalars _ ((d .central)^4 * (d .a * d .b * d .c)^2)
    ((d .central)^2 * (d .a)^2 * d .b * d .c)
    ((d .central)^2 * d .a * (d .b)^2 * d .c)
    ((d .central)^2 * d .a * d .b * (d .c)^2)
  intro n o u
  rw [MulAut.mul_apply, hd, hd, square_scalars]
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,mul_inv,Units.val_mul,mul_assoc]

theorem PairedToral.norm_inner (ha : PairedToral a) :
    (a * graphRotation F)^3 ∈ (MulAut.conj : Projective F →* _).range := by
  obtain ⟨d,hd⟩ := ha
  let t := (d .central)^3 * (d .a * d .b * d .c)^2
  apply inner_of_coroot_scalars _ ((d .central)^6 * (d .a * d .b * d .c)^3) t t t
  intro n o u
  have rot : n.rotate.rotate.rotate = n := by cases n <;> rfl
  rw [pow_succ,pow_two]
  simp only [MulAut.mul_apply,graphRotation_pin,hd]
  rw [norm_scalars d, rot]
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,mul_inv,Units.val_mul,mul_assoc]

variable {G : Type*} [Group G]

theorem PairedToral.square (ha : PairedToral a) (π : MulAut (Projective F) →* G)
    (hk : π.ker = (MulAut.conj : Projective F →* _).range) : π a * π a = 1 := by
  rw [← map_mul,← MonoidHom.mem_ker,hk]
  exact ha.square_inner

theorem PairedToral.fixed (ha : PairedToral a) (π : MulAut (Projective F) →* G)
    (hk : π.ker = (MulAut.conj : Projective F →* _).range)
    (hc : Commute (π a) (π (graphRotation F))) : π a = 1 := by
  have he : π ((a * graphRotation F)^3) = 1 := by
    rw [← MonoidHom.mem_ker,hk]
    exact ha.norm_inner
  have hr : graphRotation F ^ 3 = 1 := by
    rw [pow_succ,pow_two]
    exact (graphFrame F).ρ_cube
  rw [map_pow,map_mul,hc.mul_pow,← map_pow π (graphRotation F),hr,map_one,mul_one,pow_succ,pow_two,
    ha.square π hk,one_mul] at he
  exact he

end Doro.D4
