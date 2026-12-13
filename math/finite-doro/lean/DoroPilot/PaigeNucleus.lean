import DoroPilot.PaigeAlgebra

/-!
# The nucleus of the Paige loop

The projective sign in an associativity test is resolved before using the Zorn
coordinates. The two upper unipotents `1 ± n` give the two tests needed for this step.
Three pairs of coordinate directions then detect all nonscalar entries.
-/

namespace Doro.Zorn

variable {F : Type*} [Field F]

private def plus (x y : Matrix F) : Matrix F := ⟨x.a+y.a, x.α+y.α, x.β+y.β, x.b+y.b⟩
private def minus (x y : Matrix F) : Matrix F := ⟨x.a-y.a, x.α-y.α, x.β-y.β, x.b-y.b⟩

private def coord (x : Matrix F) : Fin 8 → F :=
  ![x.a,x.α.1,x.α.2.1,x.α.2.2,x.β.1,x.β.2.1,x.β.2.2,x.b]

omit [Field F] in
private theorem matrix_ext_coord {x y : Matrix F} (h : ∀ i, coord x i = coord y i) : x = y := by
  ext <;> first
    | exact h 0 | exact h 1 | exact h 2 | exact h 3
    | exact h 4 | exact h 5 | exact h 6 | exact h 7

private theorem coord_plus (u v : Matrix F) (i : Fin 8) :
    coord (plus u v) i = coord u i + coord v i := by fin_cases i <;> rfl

private theorem coord_minus (u v : Matrix F) (i : Fin 8) :
    coord (minus u v) i = coord u i - coord v i := by fin_cases i <;> rfl

private theorem coord_neg (u : Matrix F) (i : Fin 8) : coord (neg u) i = -coord u i := by
  fin_cases i <;> rfl

private theorem mul_plus (x y z : Matrix F) :
    mul x (plus y z) = plus (mul x y) (mul x z) := by
  ext <;> dsimp [mul,plus,dot,cross,scale] <;> ring

private theorem mul_minus (x y z : Matrix F) :
    mul x (minus y z) = minus (mul x y) (mul x z) := by
  ext <;> dsimp [mul,minus,dot,cross,scale] <;> ring

/-- If two affine lines through the same nonzero vector agree up to sign at both
parameters +1 and -1, their direction vectors agree in every characteristic. -/
theorem cancel_two_signs {ι : Type*} (a b c : ι → F) (ha : ∃ i, a i ≠ 0)
    (hp : (∀ i, a i + b i = a i + c i) ∨ (∀ i, a i + b i = -(a i + c i)))
    (hm : (∀ i, a i - b i = a i - c i) ∨ (∀ i, a i - b i = -(a i - c i))) :
    ∀ i, b i = c i := by
  rcases hp with h | p
  · exact fun i => add_left_cancel (h i)
  rcases hm with h | m
  · intro i; linear_combination -(h i)
  by_cases htwo : (2 : F) = 0
  · intro i; linear_combination p i - (a i + c i)*htwo
  · obtain ⟨j,hj⟩ := ha
    have h : 2*2*a j = 0 := by linear_combination p j + m j
    exact False.elim ((mul_ne_zero (mul_ne_zero htwo htwo) hj) h)

private def upper (v : Vec F) : Matrix F := ⟨0,v,0,0⟩

private def upperUnit (v : Vec F) : NormOne F :=
  ⟨plus oneMatrix (upper v), by simp [norm,plus,oneMatrix,upper,dot]⟩

private theorem assoc_up_to_sign (x : NormOne F) (hn : project x ∈ nucleus (Paige F))
    (y z : NormOne F) :
    mul (mul x.val y.val) z.val = mul x.val (mul y.val z.val) ∨
    mul (mul x.val y.val) z.val = neg (mul x.val (mul y.val z.val)) := by
  have h := (hn (project y) (project z)).1
  rcases (project_eq_iff ((x*y)*z) (x*(y*z))).mp h with hpos | hneg
  · exact Or.inl (congrArg Subtype.val hpos)
  · exact Or.inr (congrArg Subtype.val hneg)

private theorem strict_upper_assoc (x : NormOne F) (hn : project x ∈ nucleus (Paige F))
    (y : NormOne F) (v : Vec F) :
    mul (mul x.val y.val) (upper v) = mul x.val (mul y.val (upper v)) := by
  let A := mul x.val y.val
  let B := mul A (upper v)
  let C := mul x.val (mul y.val (upper v))
  have ha : ∃ i, coord A i ≠ 0 := by
    by_contra! hz
    have zn : norm A = 0 := by
      dsimp [norm,dot]
      simp only [show A.a = 0 from hz 0, show A.α.1 = 0 from hz 1,
        show A.α.2.1 = 0 from hz 2, show A.α.2.2 = 0 from hz 3, zero_mul, add_zero, sub_zero]
    have q : norm A = 1 := (x*y).property
    exact one_ne_zero (q.symm.trans zn)
  have hp := assoc_up_to_sign x hn y (upperUnit v)
  have hm := assoc_up_to_sign x hn y
    (⟨minus oneMatrix (upper v), by simp [norm,minus,oneMatrix,upper,dot]⟩ : NormOne F)
  dsimp only [upperUnit] at hp
  simp only [mul_plus, mul_one_matrix] at hp
  apply matrix_ext_coord
  apply cancel_two_signs (coord A) (coord B) (coord C) ha
  · rcases hp with h | h
    · exact Or.inl (fun i => by simpa only [coord_plus] using congrArg (coord · i) h)
    · exact Or.inr (fun i => by simpa only [coord_plus,coord_neg] using congrArg (coord · i) h)
  · change mul A (minus oneMatrix (upper v)) = mul x.val (mul y.val (minus oneMatrix (upper v))) ∨
      mul A (minus oneMatrix (upper v)) = neg (mul x.val (mul y.val (minus oneMatrix (upper v)))) at hm
    simp only [mul_minus,mul_one_matrix] at hm
    rcases hm with h | h
    · exact Or.inl (fun i => by simpa only [coord_minus] using congrArg (coord · i) h)
    · exact Or.inr (fun i => by simpa only [coord_minus,coord_neg] using congrArg (coord · i) h)

/-- The three cyclic pairs of upper coordinate unipotents detect all nonscalar entries. -/
private theorem scalar_of_nuclear_projection (x : NormOne F) (hn : project x ∈ nucleus (Paige F)) :
    x.val.a = x.val.b ∧ x.val.α = 0 ∧ x.val.β = 0 := by
  let u : Vec F := (1,0,0)
  let v : Vec F := (0,1,0)
  let w : Vec F := (0,0,1)
  have test (p q : Vec F) (i : Fin 8) := congrArg (coord · i)
    (strict_upper_assoc x hn (upperUnit p) q)
  have hab := test u v 6
  have hw := test u v 0
  have hu := test v w 0
  have hv := test w u 0
  have hr := test u v 2
  have hs := test u v 1
  have ht := test v w 2
  dsimp [coord,mul,plus,oneMatrix,upperUnit,upper,dot,cross,scale,u,v,w] at hab hu hv hw hr hs ht
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hab
  · ext <;> dsimp
    · linear_combination -hu
    · linear_combination -hv
    · linear_combination -hw
  · ext <;> dsimp
    · linear_combination -hr
    · linear_combination hs
    · linear_combination ht

/-- Over every field, the projective norm-one split octonion loop has trivial nucleus. -/
theorem paige_nucleus_eq_one (F : Type*) [Field F] : nucleus (Paige F) = {1} := by
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr one_mem_nucleus)
  rintro c hc
  obtain ⟨x,rfl⟩ := project_surjective c
  obtain ⟨hab,hα,hβ⟩ := scalar_of_nuclear_projection x hc
  have hs : x.val.a ^ 2 = 1 := by
    simpa [norm, dot, hα, hβ, ← hab, pow_two] using x.property
  apply (project_eq_iff x 1).mpr
  rcases sq_eq_one_iff.mp hs with h | h
  · left
    apply Subtype.ext
    change x.val = oneMatrix
    ext <;> simp [oneMatrix, hα,hβ,← hab,h]
  · right
    apply Subtype.ext
    change x.val = neg oneMatrix
    ext <;> simp [neg,oneMatrix,hα,hβ,← hab,h]

end Doro.Zorn
