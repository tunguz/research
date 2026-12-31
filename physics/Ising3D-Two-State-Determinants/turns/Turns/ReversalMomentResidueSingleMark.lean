import Turns.ReversalMomentResidueSinglePack

/-!
# First-face images of H, U and the pair factors

The three distinct zero-slope monomials on the first axis are
τ²/D₁, wτ/D₁ and w²/D₁. Their images remember respectively
0, 1 and 2 powers of the independent parameter-weight marker.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone.SingleFace
open PowerSeries LastPole.Tensor

variable {R A : Type*} [CommRing R] [CommRing A] (f : SingleFace R A)

def center (p : R) : A⟦X⟧⟦X⟧ := C (C (f.ι p)) * X

def inverse (i : Fin 3) (d : ℕ) : A⟦X⟧⟦X⟧ := C (C (![f.Y,0,0] i) * X^d)

def inactive (i : Fin 3) : A⟦X⟧⟦X⟧ := C (C (![0,f.d₂,f.d₃] i))

theorem mark_scalar (a : R) : f.mark (scalar a) = f.center a := by
  rw [scalar,f.mark_mul (cone_C (good_single 0 _ (by decide))) cone_X,mark_X,mark_C,eval_zero]
  rfl

theorem mark_w : f.mark w = 0 := by
  simp [w,v,eval_single,slope₁]

theorem mark_τ : f.mark τ = 0 := by
  simp [τ,v,eval_single,slope₁]

theorem mark_w₂ (i : Fin 3) : f.mark (w^2*invD i) = f.inverse i 2 := by
  rw [sq,w,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,slope₁,axis,inverse]

theorem mark_wτ (i : Fin 3) : f.mark (w*τ*invD i) = f.inverse i 1 := by
  rw [w,τ,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,slope₁,axis,inverse]

theorem mark_τ₂ (i : Fin 3) : f.mark (τ^2*invD i) = f.inverse i 0 := by
  rw [sq,τ,invD,v_mul,v_mul]
  fin_cases i <;> norm_num [v,eval_single,slope₁,axis,inverse]

theorem mark_D (i : Fin 3) : f.mark (D i) = f.inactive i := by
  fin_cases i <;> norm_num [D,v,eval_single,slope₁,axis,inactive]

theorem mark_two : f.mark 2 = 2 := by
  rw [show (2:S R) = 1+1 by ring,map_add,mark_one]
  ring

theorem mark_four : f.mark 4 = 4 := by
  rw [show (4:S R) = 2*2 by ring,f.mark_mul cone_two cone_two,mark_two]
  ring

theorem mark_eight : f.mark 8 = 8 := by
  rw [show (8:S R) = 2*4 by ring,f.mark_mul cone_two cone_four,mark_two,mark_four]
  ring

local macro "single_safe" : tactic =>
  `(tactic| repeat' first | apply cone_one | apply cone_two | apply cone_four | apply cone_eight | apply cone_w | apply cone_scalar | apply cone_τ | apply cone_D | apply cone_w₂ | apply cone_wτ | apply cone_τ₂ | apply cone_dx | apply ConeSeries.add | apply ConeSeries.sub | apply ConeSeries.mul | apply ConeSeries.pow)

theorem mark_Dx (x : R) (i : Fin 3) :
    f.mark (Dx (scalar x) τ (D i)) = (1-f.center x)^2 + f.center x * f.inactive i := by
  unfold Dx
  simp (disch := single_safe) only [mark_mul,mark_pow,map_add,map_sub,mark_one,mark_scalar,
    mark_τ,mark_D,mul_zero,add_zero]

theorem mark_Δ (x j : R) :
    f.mark (Δ (scalar x) (scalar j) τ) = Δ (f.center x) (f.center j) 0 := by
  unfold Δ
  simp (disch := single_safe) only [mark_mul,mark_pow,map_add,map_sub,mark_one,mark_scalar,
    mark_τ,mark_two,mark_four]

def topH (x j p e : R) (i : Fin 3) : A⟦X⟧⟦X⟧ :=
  let h := (1-f.center x)^2 + f.center x * f.inactive i
  h + f.inverse i 2 * (2*f.center p+8*f.center e) * (h + 2*f.center j) +
    f.center j * (f.inverse i 0+f.inactive i-2)

def topU (x j q g b : R) (i : Fin 3) : A⟦X⟧⟦X⟧ :=
  let h := (1-f.center x)^2 + f.center x * f.inactive i
  (f.inverse i 2*(2*f.center g) + f.inverse i 1*f.center b) * (h + 2*f.center j) +
    f.center q*(f.inverse i 0 - 4 + f.inactive i)

def topPair (i j : Fin 3) : A⟦X⟧⟦X⟧ :=
  f.inactive i * f.inverse j 2 + f.inactive j * f.inverse i 2

theorem mark_pH (x j p e : R) (i : Fin 3) :
    f.mark (pH x j p e i) = f.topH x j p e i := by
  unfold pH topH
  simp (disch := single_safe) only [mark_mul,mark_pow,map_add,map_sub,mark_one,mark_two,
    mark_eight,mark_scalar,mark_τ,mark_w,mark_Dx,mark_D,mark_w₂,mark_τ₂]
  simp

theorem mark_pU (x j q e g b : R) (i : Fin 3) :
    f.mark (pU x j q e g b i) = f.topU x j q g b i := by
  unfold pU topU
  simp (disch := single_safe) only [mark_mul,mark_pow,map_add,map_sub,mark_one,mark_two,
    mark_scalar,mark_τ,mark_w,mark_Dx,mark_D,mark_w₂,mark_wτ,mark_τ₂]
  norm_num

theorem mark_pPair (i j : Fin 3) : f.mark (pPair R i j) = f.topPair i j := by
  unfold pPair topPair
  simp (disch := single_safe) only [mark_mul,map_add,map_sub,mark_two,mark_D,mark_w₂,
    mark_pow,mark_w]
  simp

def rawFace (x j q p e g b : R) : A⟦X⟧⟦X⟧ :=
  let h := f.topH x j p e
  let u := f.topU x j q g b
  core h u - f.center e * Δ (f.center x) (f.center j) 0 *
    (f.topPair 0 1 * (h 2 + u 2) + f.topPair 1 2 * (h 0 + u 0) + f.topPair 2 0 * (h 1 + u 1))

theorem mark_raw (x j q p e g b : R) :
    f.mark (symbol x j q p e g b) = f.rawFace x j q p e g b := by
  rw [packed,core]
  simp (disch := repeat' first | apply cone_pH | apply cone_pU | apply cone_pPair | apply cone_scalar | apply cone_two | apply cone_delta | apply ConeSeries.add | apply ConeSeries.mul) only [mark_mul,map_add,map_sub,mark_two,mark_scalar,
      mark_pH,mark_pU,mark_pPair,mark_Δ]
  rfl

end Turns.ReversalMoment.Cone.SingleFace
