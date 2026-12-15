import EvansUnscaleEnds

/-! Generic endpoint estimates for the rational coefficient format.
At infinity we reverse numerator and denominator polynomials exactly.
At the horizon we can clear the sole vanishing factor using a power of y. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans
open Symbol

def totalDegree (d : Den) := d.r + d.x + d.a + 2*d.z
def properFraction (f : Fraction) : Prop := ∀ t ∈ f.num, t.r ≤ totalDegree f.den
instance (f : Fraction) : Decidable (properFraction f) := by
  unfold properFraction
  infer_instance

def reverseNum (n : ℕ) (z u : ℝ) : List Piece → ℝ
  | [] => 0
  | t::a => (t.c:ℝ) * z^(n-t.r) * (![1,u,u^2] t.w) + reverseNum n z u a

def reverseDen (d : Den) (z : ℝ) :=
  (d.c:ℝ) * (5+7*z)^d.x * (5+26*z)^d.a * (125+350*z+1176*z^2)^d.z

def reverseVal (f : Fraction) (z u : ℝ) : ℝ :=
  reverseNum (totalDegree f.den) z u f.num * (reverseDen f.den z)⁻¹

theorem reverseNum_eq (n : ℕ) (y u : ℝ) (l : List Piece) (hy : 0 < y)
    (hp : ∀ t ∈ l, t.r ≤ n) :
    y^n * reverseNum n y⁻¹ u l = Fraction.param y u l := by
  induction l with
  | nil => simp [reverseNum,Fraction.param]
  | cons t l ih =>
    have ht := hp t (List.mem_cons_self ..)
    have h : y^n * (y⁻¹)^(n-t.r) = y^t.r := by
      rw [inv_pow,pow_sub₀ _ hy.ne' ht]
      field_simp
    rw [reverseNum,Fraction.param,mul_add,ih (fun x hx => hp _ (List.mem_cons_of_mem _ hx))]
    rw [mul_comm (t.c:ℝ), ← mul_assoc, ← mul_assoc, h,mul_comm (y^t.r)]

theorem reverseDen_eq (d : Den) {y : ℝ} (hy : 0 < y) :
    y^(totalDegree d) * reverseDen d y⁻¹ =
      (d.c:ℝ) * y^d.r * (5*y+7)^d.x * (5*y+26)^d.a *
        (125*y^2 + 350*y + 1176)^d.z := by
  have hx : 5*y+7 = y*(5+7*y⁻¹) := by field_simp
  have ha : 5*y+26 = y*(5+26*y⁻¹) := by field_simp
  have hz : 125*y^2+350*y+1176 = y^2*(125+350*y⁻¹+1176*(y⁻¹)^2) := by
    field_simp
  rw [hx,ha,hz,totalDegree,reverseDen,pow_add,pow_add,pow_add,pow_mul]
  simp only [mul_pow]
  ring

theorem reverseVal_eq (f : Fraction) (hp : properFraction f) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    reverseVal f y⁻¹ u = f.val y u := by
  rw [reverseVal,Fraction.val]
  rw [← reverseNum_eq (totalDegree f.den) _ _ _ hy hp, ← reverseDen_eq f.den hy,
    mul_inv,← mul_assoc, mul_right_comm _ _ (y^totalDegree f.den)⁻¹,
    mul_inv_cancel₀ (pow_ne_zero _ hy.ne'),one_mul]

theorem reverseVal_cont (f : Fraction) (u : ℝ) :
    ContinuousAt (fun z => reverseVal f z u) 0 := by
  have hc (n : ℕ) (l : List Piece) : Continuous (fun z => reverseNum n z u l) := by
    induction l with
    | nil => simp only [reverseNum]; exact continuous_const
    | cons a l ih =>
      simp only [reverseNum]
      exact ((continuous_const.mul (continuous_id.pow _)).mul continuous_const).add ih
  have hd : Continuous (reverseDen f.den) := by unfold reverseDen; fun_prop
  have hn : reverseDen f.den 0 ≠ 0 := by
    have hp := f.den.hc
    unfold reverseDen
    positivity
  exact (hc _ _).continuousAt.mul (hd.continuousAt.inv₀ hn)

theorem radial_fraction_infinity (f : Fraction) (hp : properFraction f) (u : ℝ) :
    Tendsto (fun y => f.val y u) atTop (𝓝 (reverseVal f 0 u)) := by
  refine ((reverseVal_cont f u).tendsto.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact reverseVal_eq f hp hy _

theorem radial_fraction_horizon (f : Fraction) (u : ℝ) (s : Rate) (a : Amplitude)
    (i : Fin 20) :
    Tendsto (fun y => f.val y u * physicalSum .inner s a y i) (𝓝[>] 0) (𝓝 0) := by
  let d := f.den
  let D := fun y : ℝ => (d.c:ℝ) * (5*y+7)^d.x * (5*y+26)^d.a *
    (125*y^2 + 350*y + 1176)^d.z
  have hd : Continuous D := by unfold D; fun_prop
  have hn : D 0 ≠ 0 := by
    have hc := d.hc
    dsimp only [D]
    positivity
  have ht := (radial_number_smooth u f.num).continuous.continuousAt.mul
    (hd.continuousAt.inv₀ hn)
  have he := (ht.continuousWithinAt (s := Ioi 0)).tendsto.mul
    (physicalSum_horizon s a d.r i)
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun y => ?_)
  simp only [Pi.mul_apply,Pi.inv_apply,D,d,Fraction.val,mul_inv,inv_pow]
  ring

#print axioms reverseVal_eq
#print axioms radial_fraction_infinity
#print axioms radial_fraction_horizon
end PC3461.Evans
