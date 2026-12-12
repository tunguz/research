import GlobalSections

/- Sufficiency on the entire regular domain. The signed interval map
and angular gauge change, with the identity on the base, give an
actual spacetime metric isometry in the covering coordinates. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

def Full (a : Space) : Prop := ∀ x ∈ band, AdSLocal.Patch a.chart x

variable {a b : Space} {x : E} {u : ℝ}

theorem Full.reg (h : Full a) (hx : x ∈ band) : Regular a.chart x :=
  (h x hx).near.self_of_nhds.1

theorem Full.sym (h : Full a) (hx : x ∈ band) (z w : E) :
    a.chart.g x z w = a.chart.g x w z := (h x hx).near.self_of_nhds.2 z w

theorem hor_identity (a b : Space) (u : ℝ) (x z : E) :
    push a b 1 u (hor x z) = hor (push a b 1 u x) (push a b 1 u z) := by
  have hT : push a b 1 u T = T := by
    change ((1:ℝ),0,u*0,1*(0+gauge a b u*0),1*(u*0)) = T
    simp [T]
  have hM : push a b 1 u M = M := by
    change ((0:ℝ),1,u*0,1*(0+gauge a b u*0),1*(u*0)) = M
    simp [M]
  have he : push a b 1 u e = e := by
    change ((0:ℝ),0,u*0,1*(1+gauge a b u*0),1*(u*0)) = e
    simp [e]
  simp [hor,L,hT,hM,he]

private theorem vertical (ha : Twisted a) (hb : Twisted b) (kk : a.K = b.K)
    (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (hx : x ∈ band) {z w : E} (hz : z ∈ V) (hw : w ∈ V) :
    a.chart.g x z w =
      b.chart.g (push a b 1 u x) (push a b 1 u z) (push a b 1 u w) := by
  have hi := Ioo_subset_Icc_self (show X x ∈ J from hx)
  obtain ⟨hg,hp,hq⟩ := same _ hi
  rw [a.metric.vertical x _ hz _ hw,b.metric.vertical _ _ (push_vert a b 1 u hz) _
    (push_vert a b 1 u hw)]
  have dθ (y : E) : α (push a b 1 u y) = α y + gauge a b u * β y := by
    change 1 * (α y + gauge a b u * β y) = _
    rw [one_mul]
  have dη (y : E) : β (push a b 1 u y) = u*β y := by
    change 1 * (u * β y) = _
    rw [one_mul]
  simp only [push_X,dθ,dη,hg,hp,hq,ha.omega hb kk sg same hi]
  ring_nf
  simp only [sg,mul_one]

theorem form_split (fa : Full a) (hx : x ∈ band) (z w : E) :
    a.chart.g x z w =
      ((-(r x ^ 2) * v z * v w + v z * r w + r z * v w) * a.G (X x)) +
      a.chart.g x (z - hor x z) (w - hor x w) := by
  have src := fa.reg hx
  have orth (y p : E) : a.chart.g x (hor x y) (p - hor x p) = 0 := by
    have hp : p - hor x p ∈ V := by simp [memV,hor]
    rw [show hor x y = v y • L x + r y • M from rfl,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,src.l _ hp,src.m _ hp,smul_zero,smul_zero,add_zero]
  have left := orth z w
  have right := (fa.sym hx _ _).trans (orth w z)
  have hh : a.chart.g x (hor x z) (hor x w) =
      (-(r x ^ 2) * v z * v w + v z * r w + r z * v w) * a.G (X x) := by
    simp only [hor,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,src.ll,src.lm,src.ml,src.mm,a.metric.warp,a.unit]
    ring
  rw [← hh]
  simp only [map_sub,LinearMap.sub_apply] at left right ⊢
  linarith

theorem spacetime (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (kk : a.K = b.K) (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q)
    (hx : x ∈ band) (z w : E) :
    a.chart.g x z w =
      b.chart.g (push a b 1 u x) (push a b 1 u z) (push a b 1 u w) := by
  have hz : z - hor x z ∈ V := by simp [memV,hor]
  have hw : w - hor x w ∈ V := by simp [memV,hor]
  have eg := (same _ (Ioo_subset_Icc_self (show X x ∈ J from hx))).1
  rw [form_split fa hx,form_split fb (push_mem a b 1 sg hx),
    vertical ha hb kk sg same hx hz hw,map_sub (push a b 1 u),
    map_sub (push a b 1 u) w,hor_identity,hor_identity,
    push_X,eg,push_v,push_v,push_r,push_r,push_r]

theorem canonical (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (kk : a.K = b.K) (sg : u^2 = 1) (same : Same u a.G a.P a.Q b.G b.P b.Q) :
    PatchIso a b band (push a b 1 u) := by
  have sm (x : E) : ContDiffAt ℝ 3 (push a b 1 u) x :=
    (push a b 1 u).contDiff.contDiffAt
  have map := fun x (hx : x ∈ band) => push_mem a b 1 sg hx
  have der (x : E) : D (push a b 1 u) x = push a b 1 u :=
    (push a b 1 u).hasFDerivAt.fderiv
  refine ⟨⟨band_open,fun _ hx => fa.reg hx,fun x hx => fb.reg (map x hx),
    fun x _ => (sm x).of_le (by norm_num),?_,?_⟩,band_connected,fun _ hx => hx,map,
    fun x _ => sm x,fa,fun x hx => fb _ (map x hx)⟩
  · intro x _
    rw [der]
    exact push_bij a b (by norm_num) sg
  intro x hx z w
  rw [der]
  exact spacetime fa fb ha hb kk sg same hx z w

#print axioms form_split
#print axioms spacetime
#print axioms canonical
end PC3461.Global
end
