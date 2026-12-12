import BifurcationCrossing

/- At every admissible section the regular-wave Wronskian equals the
reduced shooting determinant times a positive analytic factor. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def sectionAt (i : Index) (b t : ℝ) := coord b t 1 (i.2:ℝ)
def factor (i : Index) (b t : ℝ) := 10*shape t (sectionAt i b t)^3/(scale b t 1*b)

variable {b t x : ℝ} {i : Index}

theorem speed_neg (t x : ℝ) : speed (-t) (-x)= -speed t x := by unfold speed; ring

theorem Region.finish_decode (h : Region b t) (s : param b t 0 ∈ domain i)
    (d : Decodes i (param b t 0)) :
    sectionAt i b t ∈ Global.J ∧
    endData i (param b t 0)=
      (coordinate b (-t) (otherSlope t) (-(sectionAt i b t)),launch b (-t) (otherSlope t)) := by
  obtain ⟨g,p,l⟩ := model_start h zero_lt_one
  obtain ⟨k,m,n⟩ := model_finish h zero_lt_one
  have a := (read s).1
  rw [Kerr_input] at a
  have u := affine_system h zero_lt_one
  have v := Match.Local.inside u g p rfl l a
  have j : (i.2:ℝ) ∈ Ioo 0 (full b t 1) := ⟨a.choose_spec.time,v⟩
  refine ⟨coord_interior h zero_lt_one j,?_⟩
  have e : (param b t 0).2.2=spin b t := add_zero _
  have y := read_decode s d (show System (-1) 1 (param b t 0).2.2 0 (full b t 1)
    (modelG b t 1) (modelP b t 1) (modelQ b t 1) by rw [e]; exact u) g p l
  rw [y,k,m,n,e,one_mul,launch,spin_neg]
  have z : full b t 1-i.2=coordinate b (-t) (otherSlope t) (-(sectionAt i b t)) := by
    have o := inverse_coordinate h zero_lt_one (i.2:ℝ)
    unfold coordinate at o
    rw [full,coordinate,h.same,sectionAt]
    linear_combination o
  rw [z]

theorem wr_value (h : Region b t) (x : ℝ) :
    wr b t x=10*shape t x^3/(scale b t 1*b)*
      (curve b (-t) (otherSlope t) (-x)*wave b t 1 x+
        wave b (-t) (otherSlope t) (-x)*curve b t 1 x) := by
  unfold wr cross reflect opposite current
  rw [shape_neg,speed_neg,h.same]
  ring

theorem Region.decode_factor (h : Region b t) (s : param b t 0 ∈ domain i)
    (d : Decodes i (param b t 0)) (j : x ∈ Global.J) :
    0<factor i b t ∧ wr b t x=factor i b t * determinant i (param b t 0) := by
  obtain ⟨l,e⟩ := h.finish_decode s d
  refine ⟨div_pos (mul_pos (by norm_num) (pow_pos (h.shape_pos l) _))
    (mul_pos (h.scale_pos zero_lt_one) h.pos),?_⟩
  rw [wr_same h j l,wr_value h,determinant,terminalB,terminalW,e,Kerr_input]
  simp only [curve,wave,sectionAt,inverse_coordinate h zero_lt_one,factor]

theorem Region.factor_analytic (h : Region b t) (i : Index) :
    AnalyticAt ℝ (fun c => factor i c t) b := by
  have s : AnalyticAt ℝ (fun c => scale c t 1) b := by
    unfold scale
    fun_prop (disch := norm_num [h.pos.ne',h.forward.ne'])
  unfold factor shape sectionAt coord
  fun_prop (disch := first | exact (h.scale_pos zero_lt_one).ne' | exact (mul_pos (h.scale_pos zero_lt_one) h.pos).ne')

theorem coordinates_analytic (b t e : ℝ) :
    AnalyticAt ℝ (fun z : Triple => param z.1 z.2.1 z.2.2) (b,t,e) := by
  unfold param spin nearP nearG Nodal.kerr mid
  fun_prop

theorem param_analytic (b t e : ℝ) :
    AnalyticAt ℝ (fun c => param c t e) b :=
  (coordinates_analytic b t e).comp (f:=fun c => (c,t,e)) (by fun_prop)

theorem transversality (h : Region b t) (s : Chart i (param b t 0))
    (z : determinant i (param b t 0)=0) :
    deriv (fun c => determinant i (param c t 0)) b≠0 := by
  have j : (0:ℝ) ∈ Global.J := by unfold Global.J; norm_num
  have l := param_analytic b t 0
  have d := s.analytic.comp (f:=fun c => param c t 0) l
  have e : (fun c => wr c t 0) =ᶠ[𝓝 b] (fun c => factor i c t * determinant i (param c t 0)) := by
    filter_upwards [h.line,l.continuousAt.eventually s.near] with c p k
    exact (p.decode_factor k.1.1 k.2.1 j).2
  have a := crossing h j (e.eq_of_nhds.trans (by simp [z]))
  have o : DifferentiableAt ℝ (fun c => determinant i (param c t 0)) b := d.differentiableAt
  rw [e.deriv_eq,deriv_fun_mul (h.factor_analytic i).differentiableAt o] at a
  intro u
  simp only [z,u,mul_zero,add_zero,ne_eq,not_true_eq_false] at a

#print axioms Region.decode_factor
#print axioms transversality
end PC3461.Bifurcation
end
