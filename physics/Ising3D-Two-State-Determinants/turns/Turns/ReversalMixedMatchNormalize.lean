import Turns.ReversalMixedChart

/-!
# Rescaling the mixed branch to straighten the first pole

The scale and coordinates change. The original matrix triple, pressure
multiplier and matching equations stay unchanged.
-/

noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {c : ℚ} (x : RepeatScaled c K) (μ : integers K) (hμ : μ*x.M=1)

/-- Absorb a unit M into the scale ρ. -/
def normalize (x : RepeatScaled c K) (μ : integers K) (hμ : μ*x.M=1) :
    RepeatScaled c K :=
  have hm : (μ:K)*(x.M:K) = 1 := congrArg (integers K).subtype hμ
  have hscale (z : integers K) :
      (x.ρ:K)*z = (↑(x.ρ*x.M):K)*↑(μ*z) := by
    change _ = ((x.ρ:K)*x.M)*((μ:K)*z)
    linear_combination -(x.ρ:K)*(z:K)*hm
  {
    U := x.U
    V := x.V
    W := x.W
    s := x.s
    ρ := x.ρ*x.M
    M := 1
    B := μ*x.B
    D := μ*x.D
    E := μ^2*x.E
    G := μ*x.G
    I := μ*x.I
    y := (μ:K)*x.y
    rows := x.rows
    ne := x.ne
    small := x.small
    diff := x.diff
    det := x.det
    rho_ne := mul_ne_zero x.rho_ne (right_ne_zero_of_mul_eq_one hm)
    rho_small := by rw [map_mul,x.rho_small,zero_mul]
    a := by rw [x.a]; simp
    b := x.b.trans (hscale _)
    d := x.d.trans (hscale _)
    e := by
      rw [x.e]
      change _ = ((x.ρ:K)*x.M)^2*((μ:K)^2*x.E)
      linear_combination -(x.ρ:K)^2*(x.E:K)*((μ:K)*x.M+1)*hm
    g := x.g.trans (hscale _)
    i := x.i.trans (hscale _)
    y_eq := by
      change _ = _ / ((x.ρ:K)*x.M)
      rw [x.y_eq,eq_div_iff (mul_ne_zero x.rho_ne (right_ne_zero_of_mul_eq_one hm)),
        mul_comm (x.ρ:K),mul_mul_mul_comm,hm,one_mul,div_mul_cancel₀ _ x.rho_ne]
    y_small := by
      rw [norm_mul,(unit_iff_norm_one μ).mp (isUnit_iff_exists_inv.mpr ⟨x.M,hμ⟩),one_mul]
      exact x.y_small
    d_eq := by rw [map_mul,x.d_eq,← map_mul,hμ]
    e_eq := by rw [map_mul,x.e_eq,mul_zero]
    g_eq := by rw [map_mul,x.g_eq,mul_zero]
    i_eq := by rw [map_mul,x.i_eq,mul_zero]
    unit := Or.inl (by rw [map_one]; exact one_ne_zero)
  }

theorem normalize_p : p (normalize x μ hμ) = μ*p x := by
  change μ*x.D-1 = μ*(x.D-x.M)
  rw [mul_sub,hμ]

theorem normalize_q : q (normalize x μ hμ) = μ*q x := by
  change μ*x.G - (x.ρ*x.M)*1*(μ*x.B) = μ*(x.G-x.ρ*x.M*x.B)
  ring

theorem normalize_l : l (normalize x μ hμ) = μ*l x := by
  change 2*(μ*x.I) - 2*(x.ρ*x.M)*1*(μ*x.B) = μ*(2*x.I-2*x.ρ*x.M*x.B)
  ring

end Turns.ReversalMixed.Match
