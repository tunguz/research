import EvansCodazziJunction
import EvansAlignment
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The logarithmic radial derivative of the rational coefficient table.
Separate formula and value proofs permit exact polynomial verification. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol
open Scalar

def numDot : List Piece → Scalar
  | [] => 0
  | t::a => int t.r * int t.c * r ^ t.r *
      (![1, Scalar.w, Scalar.w^2] t.w) + numDot a

def denLog (d : Den) : Scalar :=
  int d.r + int d.x * (int 5*r*inv {x := 1}) + int d.a * (int 5*r*inv {a := 1}) +
    int d.z * ((int 250*r+int 350)*r*inv {z := 1})

def fracDot (f : Fraction) : Scalar :=
  numDot f.num * inv f.den - f.expr * denLog f.den

theorem param_derivative (p : Domain) (a : List Piece) :
    HasDerivAt (fun y => Fraction.param y p.w a) ((numDot a).val p / p.r) p.r := by
  have hr := p.hr
  induction a with
  | nil => simpa [Fraction.param,numDot] using hasDerivAt_const p.r (0:ℝ)
  | cons t a ih =>
    let g := ![(1:ℝ),p.w,p.w^2] t.w
    have he : (![1,Scalar.w,Scalar.w^2] t.w).val p = g := by
      unfold g
      generalize t.w = i
      fin_cases i <;> simp
    have hp := ((((hasDerivAt_id' p.r).pow t.r).const_mul (t.c:ℝ)).mul_const g).add ih
    simp only [Fraction.param,numDot,val_add,val_mul,val_pow,val_r,val_int,Int.cast_natCast,he]
    refine hp.congr_deriv ?_
    cases h : t.r with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp

def denAt (d : Den) (y : ℝ) : ℝ :=
  (d.c:ℝ) * y^d.r * (5*y+7)^d.x * (5*y+26)^d.a * (125*y^2 + 350*y + 1176)^d.z

theorem denAt_pos (d : Den) (p : Domain) : 0 < denAt d p.r := by
  have hr := p.hr
  have hc := d.hc
  unfold denAt
  positivity

theorem product_log {f g : ℝ → ℝ} {a b y : ℝ}
    (hf : HasDerivAt f (f y * a / y) y) (hg : HasDerivAt g (g y * b / y) y) :
    HasDerivAt (fun x => f x * g x) (f y * g y * (a+b) / y) y := by
  exact (hf.mul hg).congr_deriv (by ring)

theorem power_log {f : ℝ → ℝ} {y a : ℝ} (n : ℕ) (hp : 0 < y) (hq : 0 < f y)
    (hf : HasDerivAt f a y) :
    HasDerivAt (fun x => f x ^ n) (f y ^ n * (n*(a*y*(f y)⁻¹)) / y) y := by
  refine (hf.pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; field_simp

theorem den_derivative (d : Den) (p : Domain) :
    HasDerivAt (denAt d) (denAt d p.r * (denLog d).val p / p.r) p.r := by
  have hr := p.hr
  have hid := hasDerivAt_id' p.r
  have hc : HasDerivAt (fun _ : ℝ => (d.c:ℝ)) ((d.c:ℝ)*0/p.r) p.r := by
    simpa using hasDerivAt_const p.r (d.c:ℝ)
  have hx : HasDerivAt (fun y => 5*y+7) 5 p.r := by
    simpa using (hid.const_mul 5).add_const 7
  have ha : HasDerivAt (fun y => 5*y+26) 5 p.r := by
    simpa using (hid.const_mul 5).add_const 26
  have hz : HasDerivAt (fun y => 125*y^2 + 350*y + 1176) (250*p.r+350) p.r := by
    refine ((((hid.pow 2).const_mul 125).add (hid.const_mul 350)).add_const 1176).congr_deriv ?_
    norm_num
    ring
  have h := product_log (product_log (product_log (product_log hc (power_log d.r hr hr hid))
    (power_log d.x hr (by positivity) hx)) (power_log d.a hr (by positivity) ha))
    (power_log d.z hr (by positivity) hz)
  refine h.congr_deriv ?_
  norm_num [denLog,denAt,Den.val,hr.ne']

theorem fraction_derivative (p : Domain) (f : Fraction) (hf : f.radial) :
    HasDerivAt (fun y => f.val y p.w) ((fracDot f).val p / p.r) p.r := by
  have hn := param_derivative p f.num
  have hd := den_derivative f.den p
  have hp := denAt_pos f.den p
  have hr := p.hr
  refine (hn.mul (hd.inv hp.ne')).congr_deriv ?_
  have he : (inv f.den).val p = (denAt f.den p.r)⁻¹ := by
    simp [Den.val,hf.1,hf.2,denAt]
  rw [fracDot,val_sub,val_mul,val_mul,he,Fraction.expr_eq _ hf]
  change _ = (_ - Fraction.param p.r p.w f.num * (denAt f.den p.r)⁻¹ * _) / p.r
  rw [Pi.inv_apply]
  field_simp
  ring

#print axioms param_derivative
#print axioms den_derivative
#print axioms fraction_derivative
end PC3461.Evans.Symbol
