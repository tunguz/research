import BifurcationParameters

/- Exact change from the normalized affine family on [-1,1] to
an inward volume coordinate with slope κ. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def full (b t κ : ℝ) := scale b t κ*2
def coord (b t κ y : ℝ) := -1+y/scale b t κ
def modelG (b t κ y : ℝ) := warp b t (coord b t κ y)
def modelP (b t κ y : ℝ) := normP b t (coord b t κ y)
def modelQ (b t κ y : ℝ) := scale b t κ ^ 2 * normQ b t (coord b t κ y)

variable {b t κ x y : ℝ}

theorem coordinate_d (b t κ x : ℝ) :
    HasDerivAt (coordinate b t κ) (scale b t κ) x :=
  ((((hasDerivAt_id' x).const_add 1).const_mul (scale b t κ))).congr_deriv (mul_one _)

theorem inverse_coord (h : Region b t) (p : 0<κ) (x : ℝ) :
    coord b t κ (coordinate b t κ x)=x := by
  rw [coord,coordinate,mul_div_cancel_left₀ _ (h.scale_pos p).ne']
  ring

theorem inverse_coordinate (h : Region b t) (p : 0<κ) (y : ℝ) :
    coordinate b t κ (coord b t κ y)=y := by
  rw [coordinate,coord,← add_assoc,add_neg_cancel,zero_add,mul_div_cancel₀ _ (h.scale_pos p).ne']

theorem coord_left (b t κ : ℝ) : coord b t κ 0= -1 := by simp [coord]

theorem coord_right (h : Region b t) (p : 0<κ) : coord b t κ (full b t κ)=1 := by
  rw [coord,full,mul_div_cancel_left₀ _ (h.scale_pos p).ne']
  norm_num

theorem interior (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    coordinate b t κ x ∈ Ioo 0 (full b t κ) :=
  ⟨mul_pos (h.scale_pos p) (by linarith [i.1]),
    mul_lt_mul_of_pos_left (by linarith [i.2]) (h.scale_pos p)⟩

theorem coord_interior (h : Region b t) (p : 0<κ) (i : y ∈ Ioo 0 (full b t κ)) :
    coord b t κ y ∈ Global.J := by
  have a := div_pos i.1 (h.scale_pos p)
  have l := (div_lt_iff₀ (h.scale_pos p)).mpr (show y<2*scale b t κ from
    i.2.trans_eq (mul_comm _ _))
  unfold coord
  constructor <;> linarith

theorem coord_d (b t κ y : ℝ) : HasDerivAt (coord b t κ) (1/scale b t κ) y :=
  ((hasDerivAt_id' y).div_const (scale b t κ)).const_add (-1)

theorem modelQ_d (h : Region b t) (p : 0<κ) (y : ℝ) :
    HasDerivAt (modelQ b t κ) (scale b t κ*b*speed t (coord b t κ y)) y := by
  have d := ((rate b t _).comp y (coord_d b t κ y)).const_mul (scale b t κ^2)
  exact d.congr_deriv (by field_simp [(h.scale_pos p).ne'])

theorem affine_system (h : Region b t) (p : 0<κ) :
    System (-1) 1 (spin b t) 0 (full b t κ) (modelG b t κ) (modelP b t κ) (modelQ b t κ) := by
  have d := (NegativeNormalization.rebase h.kerr.system (h.scale_pos p)).1
  rw [spin_eq]
  simpa only [show (1:ℝ)- -1=2 by norm_num] using! d

theorem model_start (h : Region b t) (p : 0<κ) :
    modelG b t κ 0=nearG b t ∧ modelP b t κ 0=nearP b t ∧
    derivWithin (modelQ b t κ) (Icc 0 (full b t κ)) 0=κ := by
  have a := (affine_system h p).ordered
  refine ⟨by rw [modelG,coord_left,G_left],by rw [modelP,coord_left,P_left h],?_⟩
  rw [(modelQ_d h p _).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc a _ (left_mem_Icc.mpr a.le)),coord_left,speed,scale]
  field_simp [h.pos.ne',h.forward.ne']
  ring

theorem model_finish (h : Region b t) (p : 0<κ) :
    modelG b t κ (full b t κ)=nearG b (-t) ∧ modelP b t κ (full b t κ)=nearP b (-t) ∧
    -derivWithin (modelQ b t κ) (Icc 0 (full b t κ)) (full b t κ)=κ*otherSlope t := by
  have a := (affine_system h p).ordered
  refine ⟨by rw [modelG,coord_right h p,G_right],by rw [modelP,coord_right h p,P_right h],?_⟩
  rw [(modelQ_d h p _).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc a _ (right_mem_Icc.mpr a.le)),coord_right h p,speed,scale,otherSlope]
  field_simp [h.pos.ne',h.forward.ne']
  ring

theorem Region.affine (h : Region b t) (κ : ℝ) : affine (launch b t κ) := by
  obtain ⟨g,p,s⟩ := model_start h zero_lt_one
  have k : 0<spin b t := by rw [spin_eq]; exact h.kerr.pk
  exact ⟨⟨k,_,_,_,_,affine_system h zero_lt_one,g,p,s⟩,sub_self _⟩

theorem Region.shot (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    Can (launch b t κ) (coordinate b t κ x) ∧
    (shot (launch b t κ) (coordinate b t κ x)).1.1=warp b t x ∧
    (shot (launch b t κ) (coordinate b t κ x)).1.2.2.2=scale b t κ^2*(b*shape t x) ∧
    (shot (launch b t κ) (coordinate b t κ x)).1.2.2.1=scale b t κ*b*speed t x := by
  obtain ⟨g,q,s⟩ := model_start h p
  obtain ⟨d,e⟩ := original (a:=launch b t κ) (affine_system h p) g q rfl s (interior h p i)
  refine ⟨d,?_⟩
  simp only [e,state,modelG,(modelQ_d h p _).deriv,modelQ,inverse_coord h p,area,and_self]

theorem Region.ready (h : Region b t) (p : 0<κ) (i : x ∈ Ico (-1:ℝ) 1) :
    Ready (launch b t κ) (coordinate b t κ x) := by
  rcases i.1.eq_or_lt with e|l
  · exact Or.inl ⟨by rw [← e,coordinate]; ring,h.pos_data p⟩
  exact Or.inr (h.shot p ⟨l,i.2⟩).1

#print axioms affine_system
#print axioms model_start
#print axioms model_finish
#print axioms Region.shot
end PC3461.Bifurcation
end
