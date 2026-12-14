import AxisTaylor

/- The last coordinate is integrated from the singular end even for the
   inverse. The other three integrals change by their endpoint constant.
   This proves the inverse property for the actual integral operators. -/
open Set Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Volterra

def eps : ℝ := 1/1024

theorem eps_pos : 0 < eps := by norm_num [eps]

abbrev D := disk eps eps_pos.le
abbrev I := backward eps eps_pos.le

def emb : C(I.D, D.D) :=
  ⟨fun x => ⟨x.val,mem_closedBall_zero_iff.mpr (I.radius _ x.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

def restrictSeg (u : Ball D) : Ball I :=
  ⟨u.val.comp emb, mem_closedBall_zero_iff.mpr ((ContinuousMap.norm_le _ zero_le_one).mpr
    (fun x => in_ball u (emb x)))⟩

def clamped (x : ℝ) : D.D :=
  let y := projIcc 0 eps eps_pos.le x
  ⟨y.val, mem_closedBall_zero_iff.mpr (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg y.property.1]
    exact y.property.2)⟩

theorem clamp_eq {x : ℝ} (hx : x ∈ Icc 0 eps) : (clamped x).val = (x:ℂ) := by
  simp [clamped,projIcc_of_mem eps_pos.le hx]

def init (g a d : ℂ) : E := ![g*2⁻¹,a*10⁻¹,d*80⁻¹,0]

def velocity (u : Ball D) (i : Fin 4) (x : ℝ) : ℂ :=
  1024 * regular 0 0 0 (clamped x).val (1/1024) (u.val (clamped x)) i

theorem vel_cont (u : Ball D) (i : Fin 4) : Continuous (velocity u i) := by
  have hc : Continuous clamped := by
    apply Continuous.subtype_mk
    exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have h : Jet 0 0 0 := ⟨by norm_num, by norm_num, by norm_num⟩
  unfold velocity
  exact continuous_const.mul ((regular_rule h).cont _ _ _
    (continuous_subtype_val.comp hc) continuous_const (u.val.continuous.comp hc)
    (fun x => D.radius _ (clamped x).property) (fun _ => by norm_num)
    (fun _ => in_ball _ _) i)

theorem regular_affine (g a d t Δ : ℂ) (x : E) (i : Fin 4) (hi : i ≠ 3) :
    regular g a d t Δ x i = init g a d i + Δ * (1024 * regular 0 0 0 t (1/1024) x i) := by
  fin_cases i
  · change (g + _)*2⁻¹ = g*2⁻¹ + Δ*(1024*((0+_)*2⁻¹))
    ring
  · change (a + _)*10⁻¹ = a*10⁻¹ + Δ*(1024*((0+_)*10⁻¹))
    ring
  · change (d + _)*80⁻¹ = d*80⁻¹ + Δ*(1024*((0+_)*80⁻¹))
    ring
  · exact (hi rfl).elim

theorem int_pull (f : ℝ → ℂ) (hf : Continuous f) (w : ℂ) (a b : ℝ) :
    (∫ z in (0:ℝ)..1, w + ((b:ℂ)-a) * f ((b-a)*z+a)) = w + ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, ← Complex.ofReal_sub, ← Complex.real_smul,
    intervalIntegral.smul_integral_comp_mul_add]
  simp

theorem body (u : Ball D) {B : Region eps} (v : Ball B)
    (hv : ∀ x : B.D, ∀ y : D.D, x.val = y.val → v.val x = u.val y)
    (g a d : ℂ) (i : Fin 4) (hi : i ≠ 3)
    {b t : ℝ} (hb : b ∈ Icc 0 eps) (hs : B.start = (b:ℂ))
    (ht : t ∈ Icc 0 eps) (x : B.D) (hx : x.val = (t:ℂ)) :
    (∫ z in (0:ℝ)..1, integrand (regular g a d) v i x z) =
      init g a d i + ∫ y in b..t, velocity u i y := by
  rw [← int_pull _ (vel_cont u i)]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  have hf : theta z = z := by simp [theta,projIcc_of_mem zero_le_one hz]
  have hzi : (t-b)*z+b ∈ Icc 0 eps := by
    have he : (t-b)*z+b = (1-z) • b + z • t := by simp only [smul_eq_mul]; ring
    rw [he]
    exact convex_Icc _ _ hb ht (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel _ _)
  have hy : (sample B i x z).val = (clamped ((t-b)*z+b)).val := by
    rw [clamp_eq hzi]
    change (1 - theta z) • base B i + theta z • x.val = _
    simp only [base, ite_eq_right hi, hs, hf, hx, Complex.real_smul]
    push_cast
    ring
  simp only [integrand, atPoint, weight, ite_eq_right hi, Complex.ofReal_one, one_mul]
  rw [regular_affine _ _ _ _ _ _ _ hi,hv _ _ hy,hy,hx,hs]
  rfl

def edge (u : Ball D) : E := u.val (clamped eps)
def reverseField (u : Ball D) := regular (2*edge u 0) (10*edge u 1) (80*edge u 2)

theorem initial_edge (u : Ball D) (i : Fin 4) (hi : i ≠ 3) :
    init (2*edge u 0) (10*edge u 1) (80*edge u 2) i = edge u i := by
  fin_cases i
  · change 2*edge u 0*2⁻¹ = edge u 0
    ring
  · change 10*edge u 1*10⁻¹ = edge u 1
    ring
  · change 80*edge u 2*80⁻¹ = edge u 2
    ring
  · exact (hi rfl).elim

theorem in_segment (x : I.D) : ∃ t ∈ Icc 0 eps, x.val = (t:ℂ) := by
  have hx : x.val ∈ segment ℝ (0:ℂ) eps := x.property
  rw [segment_eq_image] at hx
  obtain ⟨z,hz,h⟩ := hx
  refine ⟨z*eps,⟨mul_nonneg hz.1 eps_pos.le,mul_le_of_le_one_left eps_pos.le hz.2⟩, ?_⟩
  rw [← h]
  simp only [smul_zero,zero_add,Complex.real_smul,Complex.ofReal_mul]

variable {g a d : ℂ} {u : Ball D}

theorem along (hu : IntegralSolution (regular g a d) u)
    {s : ℝ} (hs : s ∈ Icc 0 eps) (x : D.D) (hx : x.val = (s:ℂ)) (i : Fin 4) (hi : i ≠ 3) :
    u.val x i = init g a d i + ∫ t in (0:ℝ)..s, velocity u i t := by
  rw [hu x i]
  exact body u u (fun x y h => congrArg u.val (Subtype.ext h)) g a d i hi
    (show (0:ℝ) ∈ Icc 0 eps from ⟨le_rfl,eps_pos.le⟩) (by simp [D,disk]) hs x hx

theorem inverse_solution (hu : IntegralSolution (regular g a d) u) :
    IntegralSolution (reverseField u) (restrictSeg u) := by
  intro x i
  change u.val (emb x) i = _
  by_cases hi : i = 3
  · subst i
    rw [hu (emb x) 3]
    apply intervalIntegral.integral_congr
    intro z _
    have he : sample D 3 (emb x) z = emb (sample I 3 x z) := by
      apply Subtype.ext
      change (1 - theta z) • base D 3 + theta z • x.val =
        (1 - theta z) • base I 3 + theta z • x.val
      simp [base]
    simp only [integrand, atPoint, he]
    rfl
  obtain ⟨t,ht,hx⟩ := in_segment x
  have hr : eps ∈ Icc 0 eps := ⟨eps_pos.le,le_rfl⟩
  have hv : ∀ x : I.D, ∀ y : D.D, x.val = y.val → (restrictSeg u).val x = u.val y :=
    fun x y h => congrArg u.val (show emb x = y from Subtype.ext h)
  unfold reverseField
  rw [body u _ hv _ _ _ i hi hr rfl ht x hx,initial_edge _ i hi,
    along hu ht _ hx i hi]
  unfold edge
  rw [along hu hr _ (clamp_eq hr) i hi, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      ((vel_cont u i).intervalIntegrable _ _) ((vel_cont u i).intervalIntegrable _ _)]

theorem at_origin (hu : IntegralSolution (regular g a d) u) (i : Fin 4) (hi : i ≠ 3) :
    u.val (clamped 0) i = init g a d i := by
  have h0 : (0:ℝ) ∈ Icc 0 eps := ⟨le_rfl,eps_pos.le⟩
  rw [along hu h0 _ (clamp_eq h0) i hi, intervalIntegral.integral_same, add_zero]

structure Input (g a d : ℂ) : Prop where
  g0 : ‖g‖ ≤ 1
  a0 : ‖a‖ ≤ 6
  d0 : ‖d‖ ≤ 50

def cap : Fin 4 → ℝ := ![3/5,2/3,7/10,1]

set_option maxHeartbeats 600000 in
theorem cap_point (h : Input g a d) {t Δ : ℂ} {x : E} (ht : ‖t‖ ≤ 1/1024)
    (hs : ‖Δ‖ ≤ 1/1024) (hx : ‖x‖ ≤ 1) (i : Fin 4) :
    ‖regular g a d t Δ x i‖ ≤ cap i := by
  have b {z : ℂ} {c : ℝ} (hz : ‖z‖ ≤ c) := Bound.same 0 hz
  have h2 := b (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h4 := b (show ‖(4:ℂ)‖ ≤ 4 by norm_num)
  have h6 := b (show ‖(6:ℂ)‖ ≤ 6 by norm_num)
  have h10 := b (show ‖(10:ℂ)‖ ≤ 10 by norm_num)
  have h80 := b (show ‖(80:ℂ)‖ ≤ 80 by norm_num)
  have coord (i : Fin 4) := b ((norm_le_pi_norm x i).trans hx)
  have hG := h2.mul (coord 0)
  have hA := h10.mul (coord 1)
  have hD := h80.mul (coord 2)
  have hh := h4.mul (coord 3)
  have hC := (h6.mul hG).add h2.neg
  have hJ := ((h2.mul hC).mul (b ht)).inverse (by norm_num)
  fin_cases i
  · have R := ((b h.g0).add (((b hs).mul hA).mul hJ)).mul
      (b (show ‖(2:ℂ)⁻¹‖ ≤ 1/2 by norm_num))
    exact R.left.trans (show _ ≤ 3/5 by norm_num)
  · have V := (hC.mul hA).add hD
    have R := ((b h.a0).add (((b hs).mul V).mul hJ)).mul
      (b (show ‖(10:ℂ)⁻¹‖ ≤ 1/10 by norm_num))
    exact R.left.trans (show _ ≤ 2/3 by norm_num)
  · have V := ((h2.mul hC).add (hG.mul hh)).mul hD
    have R := ((b h.d0).add (((b hs).mul V).mul hJ)).mul
      (b (show ‖(80:ℂ)⁻¹‖ ≤ 1/80 by norm_num))
    exact R.left.trans (show _ ≤ 7/10 by norm_num)
  · have hj : Jet g a d := ⟨h.g0.trans (by norm_num),h.a0.trans (by norm_num),
      h.d0.trans (by norm_num)⟩
    exact (regular_rule hj).bounded _ _ _ ht hs hx 3

theorem cut_admissible (h : Input g a d) (hu : IntegralSolution (regular g a d) u) :
    ‖2*edge u 0‖ < 5/4 ∧ ‖10*edge u 1‖ < 7 ∧ ‖80*edge u 2‖ < 64 := by
  have hh (i : Fin 4) : ‖edge u i‖ ≤ cap i := by
    unfold edge
    rw [hu]
    apply avg_bound (f := atPoint _ _ _ _)
    intro z
    exact cap_point h (D.radius _ (sample D i (clamped eps) z).property)
      (D.span _ (clamped eps).property) (in_ball _ _) i
  have a0 : ‖edge u 0‖ ≤ 3/5 := hh 0
  have a1 : ‖edge u 1‖ ≤ 2/3 := hh 1
  have a2 : ‖edge u 2‖ ≤ 7/10 := hh 2
  norm_num [norm_mul]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem recovers (h : Input g a d) (hu : IntegralSolution (regular g a d) u)
    {w : Ball I} (hw : IntegralSolution (reverseField u) w) :
    w = restrictSeg u ∧ ∀ i : Fin 4, i ≠ 3 →
      w.val ⟨0,I.origin⟩ i = init g a d i := by
  obtain ⟨hg,ha,hd⟩ := cut_admissible h hu
  have eq : w = restrictSeg u :=
    (regular_inverse ⟨hg.le,ha.le,hd.le⟩).unique hw (inverse_solution hu)
  refine ⟨eq, ?_⟩
  intro i hi
  rw [eq]
  change u.val (emb ⟨0,I.origin⟩) i = _
  rw [along hu (show (0:ℝ) ∈ Icc 0 eps from ⟨le_rfl,eps_pos.le⟩) _ (by simp [emb]) i hi,
    intervalIntegral.integral_same, add_zero]


theorem ratio_eq (C G h t : ℂ) (hn : 1-2*C*t ≠ 0) :
    4*((-10 + -(t*(5*C*h+G*(h*h))))*(1-2*C*t)⁻¹*12⁻¹)+10/3 =
      -(t*((5*C*h+G*(h*h))+20*C)) * (1-2*C*t)⁻¹ * 3⁻¹ := by
  have h := mul_inv_cancel₀ hn
  linear_combination -10/3 * h

set_option maxHeartbeats 400000 in
theorem ratio_point {t Δ : ℂ} {x : E} (ht : ‖t‖ ≤ 1/1024) (hx : ‖x‖ ≤ 1) :
    ‖4 * regular g a d t Δ x 3 + 10/3‖ ≤ 199/1000 := by
  have b {z : ℂ} {c : ℝ} (hz : ‖z‖ ≤ c) := Bound.same 0 hz
  have h2 := b (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h4 := b (show ‖(4:ℂ)‖ ≤ 4 by norm_num)
  have h5 := b (show ‖(5:ℂ)‖ ≤ 5 by norm_num)
  have h6 := b (show ‖(6:ℂ)‖ ≤ 6 by norm_num)
  have h20 := b (show ‖(20:ℂ)‖ ≤ 20 by norm_num)
  have coord (i : Fin 4) := b ((norm_le_pi_norm x i).trans hx)
  have hG := h2.mul (coord 0)
  have hh := h4.mul (coord 3)
  have hC := (h6.mul hG).add h2.neg
  have hJ := ((h2.mul hC).mul (b ht)).inverse (by norm_num)
  have V := (((h5.mul hC).mul hh).add (hG.mul (hh.mul hh))).add (h20.mul hC)
  have M := ((((b ht).mul V).neg).mul hJ).mul (b (show ‖(3:ℂ)⁻¹‖ ≤ 1/3 by norm_num))
  have hq : 4 * regular g a d t Δ x 3 + 10/3 = _ :=
    ratio_eq _ (2*x 0) (4*x 3) _ (guard ht hx)
  rw [hq]
  exact M.left.trans (by norm_num)

theorem ratio_control {B : Region (1/1024)} {w : Ball B} (h : Jet g a d)
    (hw : IntegralSolution (regular g a d) w) (x : B.D) :
    ‖4 * w.val x 3 + 10/3‖ < 1/5 := by
  let V := fun z => atPoint (regular g a d) w 3 x z
  have hi : Continuous (integrand (regular g a d) w 3 x) :=
    (integrand_cont (regular_rule h) w 3).comp (continuous_const.prodMk continuous_id)
  have eq : 4 * w.val x 3 + 10/3 =
      ∫ z in (0:ℝ)..1, (weight 3 z:ℂ) * (4 * V z + 10/3) := by
    have hc : Continuous fun z => (weight 3 z:ℂ) * (10/3) :=
      (Complex.continuous_ofReal.comp (weight_cont 3)).mul continuous_const
    have ha : Continuous fun z => 4 * integrand (regular g a d) w 3 x z :=
      continuous_const.mul hi
    rw [hw]
    have hp (z : ℝ) : (weight 3 z:ℂ) * (4 * V z + 10/3) =
        4 * integrand (regular g a d) w 3 x z + (weight 3 z:ℂ) * (10/3) := by
      unfold integrand V
      ring
    simp_rw [hp]
    rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, mass, Complex.ofReal_one,one_mul]
  rw [eq]
  apply lt_of_le_of_lt _ (show (199:ℝ)/1000 < 1/5 by norm_num)
  apply avg_bound
  intro z
  exact ratio_point (B.radius _ (sample B 3 x z).property) (in_ball _ _)

theorem ratio_negative {B : Region (1/1024)} {w : Ball B} (h : Jet g a d)
    (hw : IntegralSolution (regular g a d) w) (x : B.D) :
    (4 * w.val x 3).re < 0 := by
  have hh := (Complex.re_le_norm _).trans_lt (ratio_control h hw x)
  rw [Complex.add_re,Complex.div_ofNat_re] at hh
  norm_num at hh ⊢
  linarith

/-- First three equations on the real interval in normalized coordinates. -/
theorem first_deriv (hu : IntegralSolution (regular g a d) u)
    {x : ℝ} (hx : x ∈ Icc 0 eps) (i : Fin 4) (hi : i ≠ 3) :
    HasDerivWithinAt (fun s => u.val (clamped s) i) (velocity u i x) (Icc 0 eps) x := by
  have h := vel_cont u i
  have hv := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 x) (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  exact ((hv.const_add (init g a d i)).hasDerivWithinAt).congr
    (fun _ hs => along hu hs _ (clamp_eq hs) _ hi) (along hu hx _ (clamp_eq hx) _ hi)

def lastRHS (u : Ball D) (s : ℝ) : ℂ :=
  3 * (s:ℂ)^2 * regular 0 0 0 (clamped s).val (1/1024) (u.val (clamped s)) 3

theorem last_cont (u : Ball D) : Continuous (lastRHS u) := by
  have hc : Continuous clamped := by
    apply Continuous.subtype_mk
    exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have h : Jet 0 0 0 := ⟨by norm_num, by norm_num, by norm_num⟩
  unfold lastRHS
  exact (show Continuous (fun s : ℝ => 3*(s:ℂ)^2) by fun_prop).mul
    ((regular_rule h).cont _ _ _ (continuous_subtype_val.comp hc)
    continuous_const (u.val.continuous.comp hc)
    (fun s => D.radius _ (clamped s).property) (fun _ => by norm_num)
    (fun _ => in_ball _ _) 3)

theorem last_integral (hu : IntegralSolution (regular g a d) u)
    {x : ℝ} (hx : x ∈ Icc 0 eps) :
    (x:ℂ)^3 * u.val (clamped x) 3 = ∫ y in (0:ℝ)..x, lastRHS u y := by
  rw [hu, ← intervalIntegral.integral_const_mul]
  have hp := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (lastRHS u) x
  rw [mul_zero, mul_one, Complex.real_smul, ← intervalIntegral.integral_const_mul] at hp
  rw [← hp]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  have hf : theta z = z := by simp [theta,projIcc_of_mem zero_le_one hz]
  have hzx : x*z ∈ Icc 0 eps :=
    ⟨mul_nonneg hx.1 hz.1, (mul_le_of_le_one_right hx.1 hz.2).trans hx.2⟩
  have he : sample D 3 (clamped x) z = clamped (x*z) := by
    apply Subtype.ext
    rw [disk_sample,clamp_eq hx,clamp_eq hzx,hf,Complex.real_smul,Complex.ofReal_mul,mul_comm]
  have heq (t Δ : ℂ) (v : E) : regular g a d t Δ v 3 = regular 0 0 0 t (1/1024) v 3 := rfl
  simp only [integrand, atPoint, he, heq, lastRHS, weight, ite_true,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- The fourth equation in divergence form for the regular mode. -/
theorem last_deriv (hu : IntegralSolution (regular g a d) u)
    {x : ℝ} (hx : x ∈ Icc 0 eps) :
    HasDerivWithinAt (fun s : ℝ => (s:ℂ)^3 * u.val (clamped s) 3)
      (lastRHS u x) (Icc 0 eps) x := by
  have h := last_cont u
  have hv := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 x) (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  exact hv.hasDerivWithinAt.congr (fun _ => last_integral hu) (last_integral hu hx)

theorem ratio_initial (hu : IntegralSolution (regular g a d) u) :
    4 * u.val (clamped 0) 3 = -10/3 := by
  have e (z : ℝ) : (sample D 3 (clamped 0) z).val = 0 := by
    rw [disk_sample,clamp_eq (show (0:ℝ) ∈ Icc 0 eps from ⟨le_rfl,eps_pos.le⟩),
      Complex.ofReal_zero,smul_zero]
  have h (Δ : ℂ) (v : E) : regular g a d 0 Δ v 3 = -10/12 := by
    change (-10 + -((0:ℂ)*_)) * (1-_*0)⁻¹*12⁻¹ = _
    ring
  rw [hu]
  simp only [integrand,atPoint,e,h]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,mass]
  norm_num

open scoped ComplexConjugate

def RealField (F : Field) : Prop :=
  ∀ t Δ v i, conj (F t Δ v i) = F (conj t) (conj Δ) (fun j => conj (v j)) i

theorem map_vec (a b c d : ℂ) (i : Fin 4) :
    conj (![a,b,c,d] i) = ![conj a,conj b,conj c,conj d] i := by
  fin_cases i <;> rfl

theorem real_regular (g a d : ℝ) : RealField (regular g a d) := by
  intro t Δ v i
  simp [regular,map_vec,map_ofNat]

theorem real_divided (g a m : ℝ) : RealField (divided g a m) := by
  intro t Δ v i
  simp [divided,map_vec,map_ofNat]

theorem real_point {r k : ℝ} {F : Field} (H : Rule r k F) (hf : RealField F)
    {B : Region r} (hb : conj B.start = B.start)
    {w : Ball B} (hw : IntegralSolution F w) (x : B.D) (hx : conj x.val = x.val) (i : Fin 4) :
    (w.val x i).im = 0 := by
  let : CompleteSpace (Ball B) := isClosed_closedBall.isComplete.completeSpace_coe
  let zero : Ball B := ⟨0,mem_closedBall_self zero_le_one⟩
  let : Nonempty (Ball B) := ⟨zero⟩
  have hc := contract B H
  have hp : Function.IsFixedPt (step H) w := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    exact funext fun j => (hw y j).symm
  have ht := hc.tendsto_iterate_fixedPoint zero
  rw [← hc.fixedPoint_unique hp] at ht
  have hn (n : ℕ) (y : B.D) (hy : conj y.val = y.val) (j : Fin 4) :
      conj (((step H)^[n] zero).val y j) = ((step H)^[n] zero).val y j := by
    induction n generalizing y j with
    | zero => exact map_zero (starRingEnd ℂ)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let v := (step H)^[n] zero
      have hi : Continuous (integrand F v j y) :=
        (integrand_cont H v j).comp (continuous_const.prodMk continuous_id)
      let L := Complex.conjCLE.toContinuousLinearMap
      change L (∫ z in (0:ℝ)..1, integrand F v j y z) =
        ∫ z in (0:ℝ)..1, integrand F v j y z
      rw [← L.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro z _
      have hs : conj (sample B j y z).val = (sample B j y z).val := by
        have hbase : conj (base B j) = base B j := by unfold base; split <;> simp [hb]
        change conj ((1-theta z) • base B j + theta z • y.val) = _
        simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,hbase,hy]
        exact (by simp only [sample,Complex.real_smul])
      have hz : (fun l => conj (v.val (sample B j y z) l)) = v.val (sample B j y z) :=
        funext (ih _ hs)
      change conj (integrand F v j y z) = _
      simp only [integrand,atPoint,map_mul,Complex.conj_ofReal,hf _ _ _ _,hs,map_sub,hy,hb,hz]
  have ev : Continuous fun p : Ball B => (p.val x i).im := by fun_prop
  have hm := (ev.tendsto w).comp ht
  apply tendsto_nhds_unique hm
  exact tendsto_const_nhds.congr (fun n =>
    (Complex.conj_eq_iff_im.mp (hn n x hx i)).symm)

#print axioms regular_affine
#print axioms along
#print axioms inverse_solution
#print axioms at_origin
#print axioms cut_admissible
#print axioms recovers
#print axioms ratio_control
#print axioms ratio_negative
#print axioms first_deriv
#print axioms last_deriv
#print axioms ratio_initial
#print axioms real_regular
#print axioms real_divided
#print axioms real_point
end PC3461.Projection.Volterra
