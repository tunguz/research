import ZeroStripReturn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- The direct return bound applies at every later cut. Integrate
the variation rows against the time left to the endpoint. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Strip
open Direct (C H L rx ry rz rw₀)

def size (x y z : ℝ) := max |x| (max (|y|/8) (|z|/20))

def amp (T₀ t : ℝ) := Real.exp (30*(T₀-t))

structure Segment (T G a d h X Y Z W : ℝ → ℝ) (w₀ : ℝ) : Prop
    extends Direct.Background T G a d h w₀ where
  short : T w₀ ≤ 1/25
  dx : ∀ w ≥ w₀, HasDerivAt X (rx (T w) (G w) (a w) (X w) (Y w)) w
  dy : ∀ w ≥ w₀, HasDerivAt Y (ry (T w) (G w) (a w) (d w) (X w) (Y w) (Z w)) w
  dz : ∀ w ≥ w₀, HasDerivAt Z (rz (T w) (G w) (d w) (h w) (X w) (Z w) (W w)) w
  dw : ∀ w ≥ w₀, HasDerivAt W (rw₀ (T w) (G w) (h w) (X w) (W w)) w
  limit : Tendsto W atTop (𝓝 0)

namespace Segment
variable {T G a d h X Y Z W : ℝ → ℝ} {w₀ w : ℝ}
variable (b : Segment T G a d h X Y Z W w₀)
include b

theorem small (hw : w₀ ≤ w) : T w ≤ T w₀ :=
  b.decreasing.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw

theorem box_at (hw : w₀ ≤ w) : Box (T w) (G w) (a w) (d w) (h w) :=
  ⟨b.box hw, (b.small hw).trans b.short⟩

theorem mode (hw : w₀ ≤ w) : |W w| ≤ 3*size (X w) (Y w) (Z w) :=
  tangent b.toBackground b.short b.dx b.dy b.dz b.dw b.limit hw

theorem amp_deriv (hw : w₀ ≤ w) :
    HasDerivAt (fun s => amp (T w₀) (T s)) (30*T w*amp (T w₀) (T w)) w := by
  refine (((b.dt w hw).const_sub (T w₀)).const_mul 30).exp.congr_deriv ?_
  unfold amp
  ring

theorem rows {m : ℝ} (hw : w₀ ≤ w) (bound : size (X w) (Y w) (Z w) ≤ m) :
    ∃ x y z, HasDerivAt X x w ∧ HasDerivAt Y y w ∧ HasDerivAt Z z w ∧
      |x| ≤ 30*T w*m ∧ |y| ≤ 240*T w*m ∧ |z| ≤ 600*T w*m := by
  have hW : |W w| ≤ 3*m := by linarith only [bound,b.mode hw]
  obtain ⟨hx,hYZ⟩ := max_le_iff.mp bound
  obtain ⟨hy,hz⟩ := max_le_iff.mp hYZ
  have hY : |Y w| ≤ 8*m := by linarith only [hy]
  have hZ : |Z w| ≤ 20*m := by linarith only [hz]
  exact ⟨_,_,_,b.dx w hw,b.dy w hw,b.dz w hw,(b.box_at hw).bound hx hY hZ hW⟩

set_option maxHeartbeats 1500000 in
theorem compare {m : ℝ} (start : size (X w₀) (Y w₀) (Z w₀) < m) (hw : w₀ ≤ w) :
    size (X w) (Y w) (Z w) < m*amp (T w₀) (T w) := by
  let F := fun s => m*amp (T w₀) (T s)
  have dF (s : ℝ) (hs : w₀ ≤ s) : HasDerivAt F (30*T s*F s) s := by
    refine ((b.amp_deriv hs).const_mul m).congr_deriv ?_
    unfold F
    ring
  have cF : ContinuousOn F (Ici w₀) :=
    fun s hs => (dF s hs).continuousAt.continuousWithinAt
  have cx : ContinuousOn X (Ici w₀) :=
    fun s hs => (b.dx s hs).continuousAt.continuousWithinAt
  have cy : ContinuousOn Y (Ici w₀) :=
    fun s hs => (b.dy s hs).continuousAt.continuousWithinAt
  have cz : ContinuousOn Z (Ici w₀) :=
    fun s hs => (b.dz s hs).continuousAt.continuousWithinAt
  have cb : ContinuousOn (fun s => size (X s) (Y s) (Z s)) (Ici w₀) :=
    cx.abs.sup ((cy.abs.div_const 8).sup (cz.abs.div_const 20))
  by_contra! bad
  let S := {s | s ∈ Ici w₀ ∧ F s ≤ size (X s) (Y s) (Z s)}
  have closed : IsClosed S := isClosed_Ici.isClosed_le cF cb
  have least := closed.isLeast_csInf ⟨w,hw,bad⟩ ⟨w₀,fun _ hi => hi.1⟩
  have first : w₀ ≤ sInf S := least.1.1
  have at_start : size (X w₀) (Y w₀) (Z w₀) < F w₀ := by simpa [F,amp] using start
  obtain ⟨ex,eyz⟩ := max_lt_iff.mp at_start
  obtain ⟨ey,ez⟩ := max_lt_iff.mp eyz
  have ix : 1 * |X w₀| < F w₀ := by linarith only [ex]
  have iy : 1/8 * |Y w₀| < F w₀ := by linarith only [ey]
  have iz : 1/20 * |Z w₀| < F w₀ := by linarith only [ez]
  apply not_lt.mpr least.1.2
  unfold size
  simp only [div_eq_inv_mul]
  rw [← one_div (8:ℝ),← one_div (20:ℝ)]
  rw [← one_mul |X (sInf S)|]
  refine max_lt (preserve first (by norm_num) cx cF ix ?_)
    (max_lt (preserve first (by norm_num) cy cF iy ?_) (preserve first (by norm_num) cz cF iz ?_))
  all_goals
    intro t ht
    have hb : size (X t) (Y t) (Z t) ≤ F t := by
      by_contra! hn
      exact (not_le.mpr ht.2) (least.2 ⟨ht.1.le,hn.le⟩)
    obtain ⟨x,y,z,hx,hy,hz,bx,by₀,bz⟩ := b.rows ht.1.le hb
  · exact ⟨_,_,hx,dF t ht.1.le,by linarith only [bx]⟩
  · exact ⟨_,_,hy,dF t ht.1.le,by linarith only [by₀]⟩
  · exact ⟨_,_,hz,dF t ht.1.le,by linarith only [bz]⟩

theorem growth (hw : w₀ ≤ w) :
    size (X w) (Y w) (Z w) ≤ size (X w₀) (Y w₀) (Z w₀)*amp (T w₀) (T w) := by
  by_contra! bad
  have pos : 0 < amp (T w₀) (T w) := Real.exp_pos _
  obtain ⟨m,hm,h⟩ := exists_between ((lt_div_iff₀ pos).mpr bad)
  exact (not_lt_of_ge ((lt_div_iff₀ pos).mp h).le) (b.compare hm hw)

end Segment

#print axioms Segment.mode
#print axioms Segment.rows
#print axioms Segment.growth
end PC3461.Projection.Zero.Strip
