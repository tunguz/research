import EvansCutoffOneForm

/-! The polar quadratic form of the single cutoff representative, including
the radial and mixed entries supported in the transition annulus. -/
open Set Matrix Finset
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol.Polar

def radialPair (U : Coord) : Square := Matrix.of fun i j => axis 4 i * U j + axis 4 j * U i

theorem paired (U v : Coord) :
    v ⬝ᵥ (radialPair U *ᵥ v) = 2 * v 4 * (v ⬝ᵥ U) := by
  norm_num [radialPair,axis,dotProduct,mulVec,Idx,Fin.sum_univ_succ]
  ring

theorem extra_radial (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (i j : Idx) :
    Real.exp (p.w*τ) * ∑ l, (extraCoef i j l).v.val p * V p.r l =
      radialPair (background p *ᵥ xi V τ p) i j := by
  rw [extraCoef_apply]
  simp only [radialPair,background,mulVec,dotProduct,of_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [met_symm k j]; ring

def movedProfile (s : Rate) (g : Amplitude) (y : ℝ) (i : Fin 10) :=
  (G y (w s) *ᵥ displacement (w s) g y) (Fin.castAdd 10 i)

theorem movedProfile_smooth (s : Rate) (g : Amplitude) :
    ContDiffOn ℝ ∞ (movedProfile s g) (Ioi 0) :=
  contDiffOn_pi.mpr fun _ => moved_smooth _ _ _

theorem cutoff_parts (s : Rate) (a b g : Amplitude) (τ : ℝ) (p : Domain)
    (hw : p.w = w s) :
    cutoffField s a b g τ p =
      harmonicField (w s) (radialProfile s a b g) τ p +
      (cutoff p.r • harmonicField (w s) (movedProfile s g) τ p +
      deriv cutoff p.r • radialPair (background p *ᵥ xi (displacement (w s) g) τ p)) := by
  ext i j
  rw [cutoff_expansion _ _ _ _ _ _ hw,joined_harmonic]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← extra_radial,hw]
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [top,Fin.append_left,Fin.append_right,Function2.v_zero,Scalar.val_zero,
    zero_mul,sum_const_zero,add_zero,harmonicField,driver,of_apply,movedProfile]

theorem angular_only (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (τ : ℝ) (p : Domain)
    (σ : ℝ) (x v : Coord) :
    pushed σ x v ⬝ᵥ (harmonicField u Q τ p *ᵥ pushed σ x v) =
      angular σ x v ⬝ᵥ (spatial (harmonicField u Q τ p) *ᵥ angular σ x v) := by
  have hr (i : Idx) := radial_zero u Q τ p i
  have hv (i : Fin 4) :
      (harmonicField u Q τ p *ᵥ pushed σ x v) i.castSucc =
      (spatial (harmonicField u Q τ p) *ᵥ angular σ x v) i := by
    rw [mulVec,dotProduct,Fin.sum_univ_castSucc]
    simp only [show Fin.last 4 = 4 from rfl,(hr _).1,zero_mul,add_zero,pushed,Fin.snoc_castSucc]
    rfl
  have hz : (harmonicField u Q τ p *ᵥ pushed σ x v) 4 = 0 := by
    simp only [mulVec,dotProduct,(hr _).2,zero_mul,sum_const_zero]
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [show Fin.last 4 = 4 from rfl,hz,mul_zero,add_zero,hv]
  simp only [pushed,Fin.snoc_castSucc]
  rfl

def cutoffDisk (s : Rate) (a b g : Amplitude) (σ : ℝ) (x v : Coord) :=
  diskField (w s) (radialProfile s a b g) σ x v +
  (cutoff (x 4) * diskField (w s) (movedProfile s g) σ x v +
   deriv cutoff (x 4) * (2 * v 4 * diskPairing s g σ x v))

theorem cutoffDisk_smooth {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g)
    {σ : ℝ} (hσ : σ^2 = 1) (v : Coord) :
    ContDiffOn ℝ ∞ (fun x => cutoffDisk s a b g σ x v) disk := by
  have hy : ContDiffOn ℝ ∞ (fun x => x 4) disk := contDiffOn_apply ℝ (fun _ => ℝ) 4 disk
  exact (h.axes hσ v).add (((cutoff_smooth.comp_contDiffOn hy).mul
    (axis_smooth hσ _ (movedProfile_smooth s g) v)).add
    (((contDiff_infty_iff_deriv.mp cutoff_smooth).2.comp_contDiffOn hy).mul
      (contDiffOn_const.mul (diskPairing_smooth s g hσ v))))

theorem cutoffDisk_agrees (s : Rate) (a b g : Amplitude) {σ : ℝ} (hσ : σ^2 = 1)
    {x : Coord} (hx : x ∈ disk) (hr : 0 < radius x) (v : Coord) :
    let p := point hσ hx hr (w s) (by linarith [(Arb.w_bounds s).1])
    cutoffDisk s a b g σ x v =
      pushed σ x v ⬝ᵥ (cutoffField s a b g (x 0) p *ᵥ pushed σ x v) := by
  intro p
  have h : p.w = w s := rfl
  have hμ : p.m = lat σ x := rfl
  rw [cutoff_parts _ _ _ _ _ _ h]
  simp only [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    paired,angular_only,pairing,hμ,pushed_regular hσ hx hr]
  have hu : 0 < w s := p.hw
  rw [cutoffDisk,axis_agrees hσ hx hr _ hu,axis_agrees hσ hx hr _ hu]
  rfl

#print axioms cutoff_parts
#print axioms cutoffDisk_smooth
#print axioms cutoffDisk_agrees
end PC3461.Evans.Symbol.Polar
