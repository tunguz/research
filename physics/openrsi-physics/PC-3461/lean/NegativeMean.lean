import NegativeBound

/- Integral identities and the equality case in the normalized negative
bound. The pointwise inequality uses ordinary polynomial arithmetic. -/
open Set Filter Topology intervalIntegral
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeMean
open NegativeBound

variable {K a b : ℝ} {G P Q : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

private theorem amgm {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 1 ≤ x^3*y^2*z) (hs : 3*x+2*y+z ≤ 6) : x = 1 ∧ y = 1 ∧ z = 1 := by
  have h : 27*(x^3*y^2*z) ≤ (x*(2*y+z))^3 := by
    linarith only [show 0 ≤ x^3*(z-y)^2*(8*y+z) by positivity]
  have hn : 3 ≤ x*(2*y+z) := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by decide : (3:ℕ) ≠ 0)
    linarith
  have hu : x*(2*y+z) ≤ x*(6-3*x) := mul_le_mul_of_nonneg_left (by linarith) hx.le
  have ex : x = 1 := by nlinarith [sq_nonneg (x-1)]
  subst x
  have ey : z = y := by
    have es : 2*y+z = 3 := by linarith
    by_contra ne
    have hn' : 0 < (z-y)^2*(8*y+z) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity)
    have he : (2*y+z)^3 = 27 := by rw [es]; norm_num
    linarith
  subst z
  refine ⟨rfl, ?_, ?_⟩ <;> linarith

def mean (a b : ℝ) (G : ℝ → ℝ) := (∫ x in a..b, G x)/(b-a)

theorem averages (h : Negative.System (-1) 1 K a b G P Q) :
    0 < mean a b G ∧ mean a b G < 1/3 ∧
    mean a b (fun x => P x/G x) = 2*(1-mean a b G) ∧
    mean a b (fun x => K/(G x*P x^2)) = 2*(1-2*mean a b G) := by
  have hab := h.ordered
  have hg := h.cg.continuousOn
  have hp := h.cp.continuousOn
  have hl : ContinuousOn (fun x => P x/G x) I := hp.div hg (fun x hx => (h.pg x hx).ne')
  have hj : ContinuousOn (fun x => K/(G x*P x^2)) I :=
    continuousOn_const.div (hg.mul (hp.pow 2)) (fun x hx =>
      mul_ne_zero (h.pg x hx).ne' (pow_ne_zero _ (h.pp x hx).ne'))
  have cd := (h.cq.derivWithin (uniqueDiffOn_Icc hab) (m := ∞) (by simp)).continuousOn
  have acc (x : ℝ) (hx : x ∈ J) : HasDerivAt (derivWithin Q I) (6*G x - 2) x := by
    refine ((h.acc x hx).congr_deriv (by ring : -2*1-6*(-1)*G x = 6*G x-2)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have iG := hg.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have iL := hl.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have iJ := hj.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have ea := integral_eq_sub_of_hasDerivAt_of_le hab.le cd acc
    ((iG.const_mul 6).sub intervalIntegrable_const)
  have eu := integral_eq_sub_of_hasDerivAt_of_le hab.le (contFlux h h.cg h.pg) h.u
    ((iL.sub intervalIntegrable_const).sub (iG.const_mul _))
  have ev := integral_eq_sub_of_hasDerivAt_of_le hab.le (contFlux h h.cp h.pp) h.v
    ((iJ.sub iL).sub (iG.const_mul _))
  rw [integral_sub (iG.const_mul 6) intervalIntegrable_const, integral_const_mul,
    integral_const, smul_eq_mul] at ea
  rw [integral_sub (iL.sub intervalIntegrable_const) (iG.const_mul _),
    integral_sub iL intervalIntegrable_const, integral_const_mul (2*(-1):ℝ) G, integral_const, smul_eq_mul,
    h.qa, h.qb, zero_mul, zero_mul] at eu
  rw [integral_sub (iJ.sub iL) (iG.const_mul _), integral_sub iJ iL,
    integral_const_mul, h.qa, h.qb, zero_mul, zero_mul] at ev
  have ht := sub_pos.mpr hab
  have hpos := integral_pos hab hg (fun x hx => (h.pg x (Ioc_subset_Icc_self hx)).le)
    ⟨a, left_mem_Icc.mpr hab.le, h.pg a (left_mem_Icc.mpr hab.le)⟩
  unfold mean
  refine ⟨div_pos hpos ht, (div_lt_iff₀ ht).mpr (by linarith [h.la,h.lb]), ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

private theorem normed {X Y Z : ℝ → ℝ} (hab : a < b)
    (hx : ContinuousOn X I) (hy : ContinuousOn Y I) (hz : ContinuousOn Z I)
    (mx : (∫ x in a..b, X x) = b-a)
    (my : (∫ x in a..b, Y x) = b-a)
    (mz : (∫ x in a..b, Z x) = b-a)
    (hp : ∀ x ∈ I, 0 < X x ∧ 0 < Y x ∧ 0 < Z x ∧ 1 ≤ X x^3*Y x^2*Z x) :
    ∀ x ∈ I, X x = 1 ∧ Y x = 1 ∧ Z x = 1 := by
  let H := fun x => 3*X x+2*Y x+Z x-6
  have ch : ContinuousOn H I := (((continuousOn_const.mul hx).add
    (continuousOn_const.mul hy)).add hz).sub continuousOn_const
  have hn (x : ℝ) (hxi : x ∈ I) (hs : H x ≤ 0) : X x = 1 ∧ Y x = 1 ∧ Z x = 1 := by
    obtain ⟨xx, yy, zz, pp⟩ := hp x hxi
    exact amgm xx yy zz pp (sub_nonpos.mp hs)
  have hpos (x : ℝ) (hxi : x ∈ Ioc a b) : 0 ≤ H x := by
    by_contra! he
    obtain ⟨xx, yy, zz⟩ := hn x (Ioc_subset_Icc_self hxi) he.le
    norm_num [H,xx,yy,zz] at he
  intro x hxi
  apply hn x hxi
  by_contra! hh
  have ip := integral_pos hab ch hpos ⟨x,hxi,hh⟩
  have ix := (hx.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le).const_mul 3
  have iy := (hy.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le).const_mul 2
  have iz := hz.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  unfold H at ip
  rw [integral_sub ((ix.add iy).add iz) intervalIntegrable_const,
    integral_add (ix.add iy) iz, integral_add ix iy, integral_const_mul 3 X,
    integral_const_mul 2 Y, integral_const, smul_eq_mul, mx, my, mz] at ip
  linarith

private theorem norm_mean {F : ℝ → ℝ} {m : ℝ} (hab : a < b) (hm : mean a b F = m)
    (hp : 0 < m) : (∫ x in a..b, F x/m) = b-a := by
  unfold mean at hm
  rw [integral_div, (div_eq_iff (sub_pos.mpr hab).ne').mp hm]
  field_simp

def cap (m : ℝ) := 8*m^3*(1-m)^2*(1-2*m)

theorem strict (h : Negative.System (-1) 1 K a b G P Q) : cap (mean a b G) < 32/729 := by
  obtain ⟨hm,hm',-⟩ := averages h
  let m := mean a b G
  change 0 < m at hm
  change m < 1/3 at hm'
  change cap m < 32/729
  by_contra! hk
  unfold cap at hk
  have eq := amgm (x := 3*m) (y := 3/2*(1-m)) (z := 3*(1-2*m))
    (by linarith) (by linarith) (by linarith) (by linarith only [hk]) (by linarith)
  linarith [eq.1]

private theorem rigid (h : Negative.System (-1) 1 K a b G P Q)
    (hk : cap (mean a b G) ≤ K) :
    ∀ x ∈ I, G x = mean a b G ∧ P x = 2*mean a b G*(1-mean a b G) ∧
      K = cap (mean a b G) := by
  obtain ⟨hm, hm', ml, mj⟩ := averages h
  let m := mean a b G
  let l := 2*(1-m)
  let j := 2*(1-2*m)
  let L := fun x => P x/G x
  let T := fun x => K/(G x*P x^2)
  change 0 < m at hm
  change m < 1/3 at hm'
  change mean a b L = l at ml
  change mean a b T = j at mj
  have pl : 0 < l := by unfold l; linarith
  have pj : 0 < j := by unfold j; linarith
  have hg := h.cg.continuousOn
  have cl : ContinuousOn L I := h.cp.continuousOn.div hg (fun x hx => (h.pg x hx).ne')
  have cj : ContinuousOn T I :=
    continuousOn_const.div (hg.mul (h.cp.continuousOn.pow 2)) (fun x hx =>
      mul_ne_zero (h.pg x hx).ne' (pow_ne_zero _ (h.pp x hx).ne'))
  have eq : cap (mean a b G) = m^3*l^2*j := by unfold cap l j m; ring
  rw [eq] at hk
  have pk : 0 < K := lt_of_lt_of_le (by positivity) hk
  have pt (x : ℝ) (hx : x ∈ I) :
      (G x/m)^3*(L x/l)^2*(T x/j) = K/(m^3*l^2*j) := by
    have pg := h.pg x hx
    have pp := h.pp x hx
    unfold L T
    field_simp
  have hp (x : ℝ) (hx : x ∈ I) : 0 < G x/m ∧ 0 < L x/l ∧ 0 < T x/j ∧
      1 ≤ (G x/m)^3*(L x/l)^2*(T x/j) := by
    have pg := h.pg x hx
    have pp := h.pp x hx
    rw [pt x hx]
    unfold L T
    exact ⟨by positivity, by positivity, by positivity, (one_le_div (by positivity)).mpr hk⟩
  have hn := normed (X := fun x => G x/m) (Y := fun x => L x/l) (Z := fun x => T x/j)
    h.ordered (hg.div_const _) (cl.div_const _) (cj.div_const _)
    (norm_mean h.ordered rfl hm) (norm_mean h.ordered ml pl) (norm_mean h.ordered mj pj) hp
  intro x hx
  obtain ⟨eg,el,ej⟩ := hn x hx
  have e₁ : G x = m := (div_eq_one_iff_eq hm.ne').mp eg
  have e₂ : P x/G x = l := (div_eq_one_iff_eq pl.ne').mp el
  have e₃ := pt x hx
  rw [eg, el, ej, one_pow, one_pow, one_mul, one_mul] at e₃
  refine ⟨e₁, ?_, ?_⟩
  · rw [(div_eq_iff (h.pg x hx).ne').mp e₂, e₁]
    unfold l m
    ring
  · rw [eq]
    exact (div_eq_one_iff_eq (by positivity : m^3*l^2*j ≠ 0)).mp e₃.symm

theorem bound (h : Negative.System (-1) 1 K a b G P Q) :
    K ≤ cap (mean a b G) ∧
    (K = cap (mean a b G) → ∀ x ∈ I, G x = mean a b G ∧
      P x = 2*mean a b G*(1-mean a b G)) := by
  constructor
  · by_contra! he
    exact he.ne' (rigid h he.le a (left_mem_Icc.mpr h.ordered.le)).2.2
  · intro he x hx
    have hr := rigid h he.ge x hx
    exact ⟨hr.1,hr.2.1⟩

private theorem mean_const {f : ℝ → ℝ} {c : ℝ} (hab : a < b)
    (hc : ∀ x ∈ I, f x = c) : mean a b f = c := by
  have he : EqOn f (fun _ => c) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hc
  unfold mean
  rw [integral_congr he, integral_const, smul_eq_mul]
  exact (div_eq_iff (sub_pos.mpr hab).ne').mpr (mul_comm _ _)

/-- Saturation is equivalent to constant warp and rotational norm. -/
theorem saturation (h : Negative.System (-1) 1 K a b G P Q) :
    K = cap (mean a b G) ↔ ∃ g p : ℝ, ∀ x ∈ I, G x = g ∧ P x = p := by
  constructor
  · exact fun he => ⟨_, _, (bound h).2 he⟩
  rintro ⟨g,p,hc⟩
  obtain ⟨-, -, ml, mj⟩ := averages h
  have eg : mean a b G = g := mean_const h.ordered (fun x hx => (hc x hx).1)
  have el : mean a b (fun x => P x/G x) = p/g :=
    mean_const h.ordered (fun x hx => by rw [(hc x hx).1, (hc x hx).2])
  have ej : mean a b (fun x => K/(G x*P x^2)) = K/(g*p^2) :=
    mean_const h.ordered (fun x hx => by rw [(hc x hx).1, (hc x hx).2])
  have ha := left_mem_Icc.mpr h.ordered.le
  have hg := (h.pg a ha).trans_eq (hc a ha).1
  have hp := (h.pp a ha).trans_eq (hc a ha).2
  rw [eg,el] at ml
  rw [eg,ej] at mj
  rw [(div_eq_iff (by positivity : g*p^2 ≠ 0)).mp mj, (div_eq_iff hg.ne').mp ml, eg]
  unfold cap
  ring

#print axioms saturation
#print axioms averages
#print axioms strict
#print axioms bound
end PC3461.NegativeMean
end
