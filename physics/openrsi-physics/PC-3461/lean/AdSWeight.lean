import AdSTwist

/- An isometry fixing one point and acting as a finite boost on its
tangent space suffices. The proof uses the logarithms of its three
positive eigenvalues and multilinearity. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSWeight
open AdSGeometry LensBoost

variable {g : Metric} {l n : E} {B : Module.End ℝ E} {F : E →L[ℝ] E}
  {R : Tensor4 E}

def Mode (F : E →L[ℝ] E) (B : Module.End ℝ E) (v : E) :=
  ∃ c w : ℝ, 0 < c ∧ Real.log c = w*Real.log 2 ∧ F v = c • v ∧ B v = w • v

structure Action (g : Metric) (l n : E) (F : E →L[ℝ] E) (B : Module.End ℝ E) : Prop where
  frame : Frame g V l n B
  up : F l = (2:ℝ) • l
  down : F n = (2:ℝ)⁻¹ • n
  fixed : ∀ u ∈ V, F u = u

private theorem Action.span (a : Action g l n F B) (P : E → Prop)
    (add : ∀ x y, P x → P y → P (x+y)) (test : ∀ u, Mode F B u → P u) (x : E) : P x := by
  obtain ⟨v,hv,eq⟩ := a.frame.split x
  rw [eq]
  apply add
  · apply add
    · exact test _ ⟨2,1,by norm_num,by simp, by rw [map_smul,a.up,smul_comm],
        by rw [map_smul,a.frame.bl,one_smul]⟩
    · exact test _ ⟨2⁻¹,-1,by norm_num,by simp,by rw [map_smul,a.down,smul_comm],
        by simp [a.frame.bn]⟩
  · exact test _ ⟨1,0,by norm_num,by simp,by simp [a.fixed v hv],by simp [a.frame.bv v hv]⟩

private def sum (R : Tensor4 E) (B : Module.End ℝ E) (u v p q : E) :=
  R (B u) v p q + R u (B v) p q + R u v (B p) q + R u v p (B q)

private theorem on_modes (hr : ∀ u v p q, R u v p q = R (F u) (F v) (F p) (F q))
    {u v p q : E} (hu : Mode F B u) (hv : Mode F B v)
    (hp : Mode F B p) (hq : Mode F B q) : sum R B u v p q = 0 := by
  obtain ⟨a,i,pa,la,ua,ui⟩ := hu
  obtain ⟨b,j,pb,lb,vb,vj⟩ := hv
  obtain ⟨c,k,pc,lc,wc,wk⟩ := hp
  obtain ⟨d,m,pd,ld,zd,zm⟩ := hq
  have eq := hr u v p q
  simp only [ua,vb,wc,zd,map_smul,LinearMap.smul_apply,smul_eq_mul] at eq
  simp only [sum,ui,vj,wk,zm,map_smul,LinearMap.smul_apply,smul_eq_mul]
  by_cases zero : R u v p q = 0
  · simp [zero]
  have prod : a*b*c*d = 1 := by
    apply mul_right_cancel₀ zero
    simp only [one_mul,mul_assoc]
    linear_combination -eq
  have lg := congrArg Real.log prod
  rw [Real.log_mul (by positivity) pd.ne',Real.log_mul (by positivity) pc.ne',
    Real.log_mul pa.ne' pb.ne',la,lb,lc,ld,Real.log_one] at lg
  have w : i+j+k+m = 0 := by
    apply mul_right_cancel₀ (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'
    simpa only [add_mul,zero_mul] using lg
  rw [← add_mul,← add_mul,← add_mul,w,zero_mul]

theorem preserves (a : Action g l n F B)
    (hr : ∀ u v p q, R u v p q = R (F u) (F v) (F p) (F q)) : Preserves R B := by
  intro u v p q
  change sum R B u v p q = 0
  refine a.span (fun u => sum R B u v p q = 0) ?_ (fun u hu => ?_) u
  · intro x y hx hy
    simp only [sum,map_add,LinearMap.add_apply] at *
    linear_combination hx + hy
  refine a.span (fun v => sum R B u v p q = 0) ?_ (fun v hv => ?_) v
  · intro x y hx hy
    simp only [sum,map_add,LinearMap.add_apply] at *
    linear_combination hx + hy
  refine a.span (fun p => sum R B u v p q = 0) ?_ (fun p hp => ?_) p
  · intro x y hx hy
    simp only [sum,map_add,LinearMap.add_apply] at *
    linear_combination hx + hy
  refine a.span (fun q => sum R B u v p q = 0) ?_ (fun q hq => ?_) q
  · intro x y hx hy
    simp only [sum,map_add] at hx hy ⊢
    linear_combination hx + hy
  exact on_modes hr hu hv hp hq

#print axioms preserves
end PC3461.AdSWeight
end
