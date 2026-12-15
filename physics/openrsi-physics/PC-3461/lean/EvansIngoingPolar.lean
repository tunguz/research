import EvansIngoingCutoff
import EvansCutoffOneForm

/-! Endpoints of the polar disks on the horizon. The radial component
of a test vector now also enters the regularized time one-form. -/
open Set Matrix
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace PC3461.Evans.Future
open Symbol
open Symbol.Polar (lat north az shape pushed)

def cap : Set Coord :=
  {x | x 4 ∈ Ico 0 (Pack.cut .inner) ∧ Polar.radius x < 1}

/-- The polar to Hopf coordinate change at azimuth φ. The overlap is
independent of the local choice of azimuth. -/
def poleChart (σ : ℝ) (x : Coord) (φ : ℝ) : Coord :=
  ![x 0,x 1-σ/2*φ,lat σ x,φ,x 4]

/-- Angular identities on a cap are independent of radius. Evaluate
them on a positive-radius slice to include the horizon itself. -/
def unitSlice (x : Coord) : Coord := ![x 0,x 1,x 2,x 3,1]

theorem unitSlice_mem {x : Coord} (hx : x ∈ cap) : unitSlice x ∈ Polar.disk :=
  ⟨zero_lt_one,hx.2⟩

theorem poleChart_mem {σ : ℝ} (hσ : σ^2 = 1) {x : Coord} (hx : x ∈ cap)
    (hr : 0 < Polar.radius x) (φ : ℝ) : poleChart σ x φ ∈ collar := by
  have h : lat σ x ^ 2 = 1 - Polar.radius x := Polar.lat_sq (x := unitSlice x) hσ (unitSlice_mem hx)
  refine ⟨hx.1,show lat σ x ∈ Ioo (-1:ℝ) 1 from ?_⟩
  constructor <;> nlinarith

def timePart (x v : Coord) :=
  (x 4)^2 / X (x 4) * v 0 - speed (x 4) / X (x 4) * v 4

def fibrePart (σ : ℝ) (x v : Coord) :=
  twist (x 4)*v 0 + v 1 - az x v / (2*(σ + lat σ x))

def capMode (s : Rate) (q : ℝ → Fin 10 → ℝ) (σ : ℝ) (x v : Coord) :=
  (Real.exp (w s * x 0) * weight s (x 4) * X (x 4)) *
    shape (q (x 4)) (lat σ x) (timePart x v) (fibrePart σ x v)
      (north σ x v) (az x v) (v 2^2 + v 3^2 + north σ x v ^ 2)

theorem capMode_agrees (s : Rate) (q : ℝ → Fin 10 → ℝ) {σ : ℝ} (hσ : σ^2 = 1)
    {x : Coord} (hx : x ∈ cap) (hr : 0 < Polar.radius x) (v : Coord) (φ : ℝ) :
    capMode s q σ x v =
      pushed σ x v ⬝ᵥ (mode s q (poleChart σ x φ) *ᵥ pushed σ x v) := by
  have h : 1 - lat σ x ^ 2 = Polar.radius x := by
    have hh : lat σ x ^ 2 = 1-Polar.radius x := Polar.lat_sq (x := unitSlice x) hσ (unitSlice_mem hx)
    rw [hh]; ring
  have hb : twist (x 4)*v 0 + (v 1 - σ/2*(az x v/Polar.radius x)) +
      lat σ x / 2 * (az x v/Polar.radius x) = fibrePart σ x v :=
    Polar.bundle (x := unitSlice x) hσ (unitSlice_mem hx) hr v (twist (x 4)*v 0)
  have hR : north σ x v ^ 2 / Polar.radius x + Polar.radius x * (az x v / Polar.radius x)^2 =
      v 2 ^ 2 + v 3 ^ 2 + north σ x v ^ 2 :=
    Polar.base_round (x := unitSlice x) hσ (unitSlice_mem hx) hr v
  have ht : frame (x 4) (lat σ x) *ᵥ pushed σ x v =
      ![timePart x v, fibrePart σ x v, north σ x v, az x v / Polar.radius x] := by
    rw [← hb]
    have hv : pushed σ x v = ![v 0,v 1 - σ/2*(az x v /Polar.radius x),north σ x v,
        az x v/Polar.radius x,v 4] := by funext i; fin_cases i <;> rfl
    rw [hv]
    funext i
    fin_cases i <;> norm_num [frame,Matrix.mulVec,dotProduct,Idx,Fin.sum_univ_succ,
      timePart] <;> ring
  simp only [mode,poleChart,Matrix.cons_val_zero,Matrix.cons_val,smul_mulVec,
    dotProduct_smul,smul_eq_mul,← mulVec_mulVec]
  rw [dotProduct_mulVec,vecMul_transpose,ht,Polar.ampl]
  simp only [Matrix.cons_val,Matrix.cons_val_zero,h,hR,mul_div_cancel₀ _ hr.ne']
  rfl

theorem capMode_smooth (s : Rate) {q : ℝ → Fin 10 → ℝ}
    (hQ : ContDiffOn ℝ ∞ q (Ico 0 (Pack.cut .inner)))
    {σ : ℝ} (hσ : σ^2 = 1) (v : Coord) :
    ContDiffOn ℝ ∞ (fun x => capMode s q σ x v) cap := by
  have he (k : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) k cap
  have hr : MapsTo (fun x => x 4) cap (Ioi (-1:ℝ)) :=
    fun _ hx => lt_of_lt_of_le (by norm_num) hx.1.1
  have hx := X_smooth.comp_contDiffOn (he 4)
  have hne (x : Coord) (h : x ∈ cap) : X (x 4) ≠ 0 := (X_pos (hr h)).ne'
  have hs := speed_smooth.comp (he 4) hr
  have hf := twist_smooth.comp_contDiffOn (he 4)
  have hm : ContDiffOn ℝ ∞ (lat σ) cap := by
    have h : ContDiffOn ℝ ∞ (fun x => 1-Polar.radius x) cap := by unfold Polar.radius; fun_prop
    exact contDiffOn_const.mul (h.sqrt (fun _ ht => (sub_pos.mpr ht.2).ne'))
  have hn : ContDiffOn ℝ ∞ (fun x => north σ x v) cap :=
    ContDiffOn.div (by fun_prop) hm (fun x h => Polar.lat_ne (x := unitSlice x) hσ (unitSlice_mem h))
  have hd : ContDiffOn ℝ ∞ (fun x => az x v / (2*(σ+lat σ x))) cap := by
    apply ContDiffOn.div
    · unfold Polar.az; fun_prop
    · fun_prop
    · exact fun _ _ => mul_ne_zero two_ne_zero (Polar.pole_ne hσ)
  have hq (i : Fin 10) : ContDiffOn ℝ ∞ (fun x => q (x 4) i) cap :=
    (contDiffOn_pi.mp hQ i).comp (he 4) (fun _ h => h.1)
  have ha : ContDiffOn ℝ ∞ (fun x => az x v) cap := by unfold Polar.az; fun_prop
  have hA : ContDiffOn ℝ ∞ (fun x => timePart x v) cap :=
    ((((he 4).pow 2).div hx hne).mul contDiffOn_const).sub
      ((hs.div hx hne).mul contDiffOn_const)
  have hB := ((hf.mul (contDiffOn_const (c := v 0))).add
    (contDiffOn_const (c := v 1))).sub hd
  have hR := (contDiffOn_const (c := v 2^2 + v 3^2)).add (hn.pow 2)
  have hp := (((contDiffOn_const (c := w s)).mul (he 0)).exp.mul
    ((weight_smooth s).comp (he 4) hr)).mul hx
  have hw : ContDiffOn ℝ ∞ (fun x => (3*lat σ x^2-1)/2) cap := by fun_prop
  exact hp.mul (((hw.mul (((((hq 0).mul (hA.pow 2)).add
    (((contDiffOn_const.mul (hq 1)).mul hA).mul hB)).add
      ((hq 4).mul (hB.pow 2))).add ((hq 7).mul hR))).add
    ((contDiffOn_const.mul hm).mul ((((((hq 2).mul hA).mul hn).add
       (((hq 3).mul hA).mul ha)).add (((hq 5).mul hB).mul hn)).add
       (((hq 6).mul hB).mul ha)))).add
    (contDiffOn_const.mul (((hq 8).mul ((hn.pow 2).sub (ha.pow 2))).add
      (((contDiffOn_const.mul (hq 9)).mul hn).mul ha))))

def SmoothCaps (G : Coord → Square) : Prop :=
  ∀ σ : ℝ, σ^2 = 1 → ∃ F : Coord → Coord → ℝ,
    (∀ v, ContDiffOn ℝ ∞ (fun x => F x v) cap) ∧
    ∀ x ∈ cap, 0 < Polar.radius x → ∀ v φ,
      F x v = pushed σ x v ⬝ᵥ (G (poleChart σ x φ) *ᵥ pushed σ x v)

def PolarFuture (H : Coord → Square) : Prop :=
  ∃ G : Coord → Square, (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) collar) ∧
    (∀ x ∈ collar, 0 < x 4 → pullback H x = G x) ∧ SmoothCaps G

theorem PolarFuture.smooth {H : Coord → Square} (h : PolarFuture H) : SmoothFuture H := by
  obtain ⟨G,hG,hp,_⟩ := h
  exact ⟨G,hG,hp⟩

theorem polar_future {s : Rate} {a B g : Amplitude} (hg : GrowingField s a B g) :
    PolarFuture (chartMode s a B g) := by
  obtain ⟨q,hq,h⟩ := radial_regular s a
  exact ⟨mode s q,mode_smooth s hq,fun _ hx hy => pullback_mode hg q h hx hy,
    fun σ hσ => ⟨capMode s q σ,capMode_smooth s hq hσ,
      fun _ hx hr => capMode_agrees s q hσ hx hr⟩⟩

theorem polar_cutoff {s : Rate} {a B g : Amplitude} (hg : GrowingField s a B g) :
    PolarFuture (chartLift s (cutoffField s a B g)) := by
  obtain ⟨G,hG,h,hp⟩ := polar_future hg
  exact ⟨G,hG,fun x hx hy => (pullback_cutoff s a B g hx hy).trans (h x hx hy),hp⟩

#print axioms polar_future
#print axioms polar_cutoff
#print axioms capMode_agrees
#print axioms capMode_smooth
end PC3461.Evans.Future
