import AdSResolution
import GlobalTwist

/- Pull the *closed-interval* system back by either inward displacement.
In particular the sign on each one-sided derivative is fixed by the axis,
and values or derivatives of the fields outside the interval play no role. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open AdSOrbit Global PositiveReduction

abbrev segment := Icc (0:ℝ) 2
abbrev inside := Ioo (0:ℝ) 2
def point (s : ℝ) := line s (-s)
def shift (s : ℝ) (G : ℝ → ℝ) := G ∘ point s
def slope (s : ℝ) (Q : ℝ → ℝ) := derivWithin Q I (-s) * s

variable {s x K : ℝ} {G P Q : ℝ → ℝ}
theorem pt (s : ℝ) : point s 0 = -s := by simp [point,line]
theorem dpt (s x : ℝ) : HasDerivAt (point s) s x := dline _ _ _
theorem maps (hs : s^2 = 1) : MapsTo (point s) segment I := by
  intro x hx
  rcases hx with ⟨l,r⟩
  rcases sq_eq_one_iff.mp hs with h|h <;> subst s <;>
    unfold point line <;> constructor <;> linarith
theorem maps' (hs : s^2 = 1) : MapsTo (point s) inside J := by
  intro x hx
  rcases hx with ⟨l,r⟩
  rcases sq_eq_one_iff.mp hs with h|h <;> subst s <;>
    unfold point line <;> constructor <;> linarith

theorem endpoint (hs : s^2 = 1) : -s ∈ I := by
  rw [← pt]
  exact maps hs (by constructor <;> norm_num)

theorem start (h : Model K G P Q) (hs : s^2 = 1) :
    0 < slope s Q ∧ Q (-s) = 0 := by
  rcases sq_eq_one_iff.mp hs with h'|h' <;> subst s
  · simpa [slope] using And.intro h.la h.qa
  · simpa [slope] using And.intro h.lb h.qb

theorem smooth (hs : s^2 = 1) (a : ContDiffOn ℝ ∞ G I) :
    ContDiffOn ℝ 1 (shift s G) segment := by
  have b : ContDiff ℝ 1 (point s) := by unfold point line; fun_prop
  exact (a.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp b.contDiffOn (maps hs)

theorem dshift (hs : s^2 = 1) (a : ContDiffOn ℝ ∞ G I) (hx : x ∈ inside) :
    deriv (shift s G) x = deriv G (point s x) * s :=
  ((dif a (maps' hs hx)).comp x (dpt s x)).deriv

theorem shift_flux {y : ℝ} (hs : s^2 = 1) (hx : x ∈ inside) (a : ContDiffOn ℝ ∞ G I)
    (e : HasDerivAt (flux Q G) y (point s x)) :
    HasDerivAt (flux (shift s Q) (shift s G)) y x := by
  have d := (e.comp x (dpt s x)).mul_const s
  rw [mul_assoc,← sq,hs,mul_one] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.eventually_mem hx] with z hz
  simp only [Global.flux, Function.comp_apply, dshift hs a hz]
  change Q (point s z) * (deriv G (point s z) * s / G (point s z)) = _
  ring

theorem inward (h : Model K G P Q) (hs : s^2 = 1) :
    RightGerm (G (-s)) (P (-s)) (slope s Q) K 2
      (shift s G) (shift s P) (shift s Q) := by
  have ud := uniqueDiffOn_Icc h.ordered
  refine ⟨by norm_num, smooth hs h.cg,smooth hs h.cp,smooth hs h.cq,?_,?_,?_,?_,
    fun _ e => h.pg _ (maps hs e),fun _ e => h.pp _ (maps hs e),
    fun _ e => h.pq _ (maps' hs e), ?_, ?_, ?_⟩
  · simp [shift,pt]
  · simp [shift,pt]
  · simp [shift,pt,(start h hs).2]
  · have h0 : (0:ℝ) ∈ segment := by constructor <;> norm_num
    have dq := ((h.cq.differentiableOn (by simp)) _ (maps hs h0)).hasDerivWithinAt
    have d := dq.comp 0 (dpt s 0).hasDerivWithinAt (maps hs)
    rw [pt] at d
    exact d.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<2) _ h0)
  · intro x hx
    have d := ((h.acc _ (maps' hs hx)).comp x (dpt s x)).mul_const s
    rw [mul_assoc,← sq,hs,mul_one] at d
    refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change _ = -2+6*G (point s x)
      ring
    · filter_upwards [isOpen_Ioo.eventually_mem hx] with z hz
      exact dshift hs h.cq hz
  · intro x hx
    apply shift_flux hs hx h.cg
    exact (h.u _ (maps' hs hx)).congr_deriv (by simp [shift])
  · intro x hx
    apply shift_flux hs hx h.cp
    exact (h.v _ (maps' hs hx)).congr_deriv (by simp [shift])

#print axioms start
#print axioms inward
end PC3461.Disk
end
