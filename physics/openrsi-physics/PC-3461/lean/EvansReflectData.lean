import EvansReflectState
import EvansBoundaryLimit

/-! The defining function is ρ = (y+7/5)⁻¹ᐟ². The normalizable jet
is ρ⁴ times a smooth even function on the doubled collar. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans.Reflect
open Pack

def collar : Set ℝ := Ioo (-(1/2:ℝ)) (1/2)
def t (r : ℝ) := 1 - (7/5)*r^2
def y (r : ℝ) := r⁻¹^2 - 7/5
def zeta (r : ℝ) := r^2 / t r

theorem t_pos {r : ℝ} (hr : r ∈ collar) : 0 < t r := by
  unfold t
  nlinarith [mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)]

theorem maps : MapsTo zeta collar (Ico 0 1) := by
  intro r hr
  have hp := t_pos hr
  refine ⟨by unfold zeta; positivity, (div_lt_one hp).mpr ?_⟩
  unfold t
  nlinarith [mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)]

theorem y_large {r : ℝ} (hr : r ∈ collar) (hne : r ≠ 0) : 1 < y r := by
  have hm := (maps hr).2
  rw [zeta,div_lt_one (t_pos hr)] at hm
  unfold t at hm
  unfold y
  rw [inv_pow,lt_sub_iff_add_lt,lt_inv_comm₀ (by norm_num) (sq_pos_of_ne_zero hne)]
  norm_num
  linarith

theorem zeta_eq {r : ℝ} (hr : r ∈ collar) (hne : r ≠ 0) : (y r)⁻¹ = zeta r := by
  have hp := t_pos hr
  have hy : 0 < y r := zero_lt_one.trans (y_large hr hne)
  rw [zeta]
  field_simp
  unfold t y
  field_simp

theorem t_eq {r : ℝ} (hne : r ≠ 0) : y r / (y r+7/5) = t r := by
  unfold y t
  rw [sub_add_cancel]
  field_simp

theorem norm_eq {r : ℝ} (hne : r ≠ 0) : r^2 * (y r + 7/5) = 1 := by
  unfold y
  rw [sub_add_cancel]
  field_simp

theorem y_deriv {r : ℝ} (hne : r ≠ 0) : HasDerivAt y (-2/r^3) r := by
  refine ((((hasDerivAt_id' r).inv hne).pow 2).sub_const (7/5)).congr_deriv ?_
  norm_num
  field_simp

def data (s : Rate) (a : Amplitude) (r : ℝ) : Vec := fun i =>
  (t r)⁻¹ ^ 2 * ∑ j, (scale .outer s i * column s j (zeta r) i) * a j

theorem data_zero (s : Rate) (a : Amplitude) :
    data s a 0 = flatten (Infinity.seed (w s) a) := by
  funext i
  simp only [data,zeta,t,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    sub_zero,inv_one,one_pow,one_mul,zero_div]
  simp only [column,ite_true,outer_initial_unscaled,outer_seed_sum]

theorem data_even (s : Rate) (a : Amplitude) (r : ℝ) : data s a (-r) = data s a r := by
  funext i
  simp [data,zeta,t]

theorem data_smooth (s : Rate) (a : Amplitude) : ContDiffOn ℝ ∞ (data s a) collar := by
  have ht : ContDiffOn ℝ ∞ t collar := by unfold t; fun_prop
  have hz : ContDiffOn ℝ ∞ zeta collar :=
    (contDiffOn_id.pow 2).div ht (fun _ hr => (t_pos hr).ne')
  apply contDiffOn_pi.mpr
  intro i
  apply ((ht.inv (fun _ hr => (t_pos hr).ne')).pow 2).mul
  exact ContDiffOn.sum (fun j _ => (contDiffOn_const.mul
    ((contDiffOn_pi.mp (column_smooth s j) i).comp hz maps)).mul contDiffOn_const)

theorem data_matches (s : Rate) (a : Amplitude) {r : ℝ} (hr : r ∈ collar) (hne : r ≠ 0)
    (i : Fin 20) : physicalSum .outer s a (y r) i = r^4 * data s a r i := by
  have hp : 0 < zeta r := div_pos (sq_pos_of_ne_zero hne) (t_pos hr)
  have hd (v : ℝ) : Symbol.diagonal .outer s v i = scale .outer s i :=
    radial_diagonal_one .outer s i
  simp only [physicalSum,physicalJet,Symbol.arg,radialEnvelope,zeta_eq hr hne,
    hd,data,column_pos s _ hp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold zeta
  ring

#print axioms y_deriv
#print axioms data_zero
#print axioms data_matches
#print axioms data_smooth
end PC3461.Evans.Reflect
