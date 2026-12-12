import ThroatVarying

/- On the full compact section the sign of the two angular turns
is the sign j of the base Jacobian. Either sign gives the same
lattice criterion. The exchange of axes is controlled separately. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {X Y V R j u : ℝ} {φ : Map q w} {y : E}

theorem phase_eq (a b : Space) (j u X Y : ℝ) (x y : E) :
    phase b (y+push a b j u (x-(X,Y,0))) = phase b y + j • phase b (push a b 1 u x) := by
  unfold phase
  simp only [map_add,map_sub,push_θ,push_η,show θ (X,Y,0) = 0 from rfl,
    show η (X,Y,0) = 0 from rfl,one_mul]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> ring

theorem varying_leaf (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (loc : Local a b φ) (src : Complete φ X Y) :
    a.K = b.K ∧ ∃ (V R j u : ℝ) (p : ℝ × ℝ), j^2=1 ∧ u^2=1 ∧
      Same u a.G a.P a.Q b.G b.P b.Q ∧ ∀ t ∈ I, ∀ z,
      φ (X,Y,orbit q (point t z)) =
        (V,R,orbit w (point (u*t) (p+j • flipPlane (swap u) z))) := by
  let x : E := (X,Y,0)
  have hx : x ∈ band := origin
  obtain ⟨j,u,y,_,js,sg,kk,same,ey,e⟩ := formula ha hb vary loc (x:=x) src hx
  have xy : ξ y = 0 := by simpa using (show ξ y = u*0 from ey)
  refine ⟨kk,v y,r y,j,u,phase b y,js,sg,same,fun t ht z => ?_⟩
  let F (r : ℝ) := φ (X,Y,orbit q (point r z))
  let G (t : ℝ) := (v y,r y,orbit w (point (u*t) (phase b y+j • flipPlane (swap u) z)))
  have cf : ContinuousOn F I := φ.continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk
      ((orbit_cont q).comp_continuousOn (point_cont z)))) (fun _ _ => src _)
  have sub : MapsTo (fun t => u*t) I I := by
    intro t ht
    rcases sq_eq_one_iff.mp sg with rfl|rfl <;> constructor <;> linarith [ht.1,ht.2]
  have cg : ContinuousOn G I := continuousOn_const.prodMk (continuousOn_const.prodMk
    ((orbit_cont w).comp_continuousOn ((point_cont _).comp (by fun_prop) sub)))
  have agree : EqOn F G J := by
    intro r₀ hr
    have mem : pack a X Y r₀ z ∈ slice x := by
      refine ⟨by change AdSGeometry.X _ ∈ J; rwa [pack_X],?_⟩
      rw [memV,map_sub,map_sub,pack_v,pack_r]
      exact ⟨sub_self X,sub_self Y⟩
    have eq := e _ mem
    rw [projection_pack ha,projection,show x = (X,Y,0) from rfl,
      phase_eq,push_pack ha hb kk sg same,phase_pack hb] at eq
    have l : v (y+push a b j u (pack a X Y r₀ z-(X,Y,0))) = v y := by
      simp [show v (X,Y,0) = X from rfl]
    have d : r (y+push a b j u (pack a X Y r₀ z-(X,Y,0))) = r y := by
      simp [show r (X,Y,0) = Y from rfl]
    have h : AdSGeometry.X (y+push a b j u (pack a X Y r₀ z-(X,Y,0))) = u*r₀ := by
      change ξ (y+push a b j u (pack a X Y r₀ z-(X,Y,0))) = u*r₀
      rw [map_add,xy,push_x,map_sub,show ξ (X,Y,0) = 0 from rfl,
        show ξ (pack a X Y r₀ z) = r₀ from pack_X _ _ _ _ _]
      ring
    rw [l,d,h] at eq
    exact eq
  exact agree.of_subset_closure cf cg Ioo_subset_Icc_self
    (by rw [show closure J = I from closure_Ioo (by norm_num)]) ht

theorem label {p : ℝ × ℝ} (src : Complete φ X Y) (js : j^2=1)
    (form : ∀ z, φ (X,Y,orbit q (point 0 z)) =
      (V,R,orbit w (point 0 (p+j • flipPlane (swap u) z)))) :
    m = n ∧ HEq w (if swap u then q⁻¹ else q) := by
  have hj : (0 : ℝ) ∈ J := by constructor <;> norm_num
  have e (z : ℝ × ℝ) : z ∈ LensLattice.lattice q ↔
      flipPlane (swap u) z ∈ LensLattice.lattice w := by
    have h := φ.injOn.eq_iff (src (orbit q (point 0 0))) (src (orbit q (point 0 z)))
    rw [form,form] at h
    have f : flipPlane (swap u) 0 = 0 := by unfold flipPlane; split <;> simp
    simp only [Prod.mk.injEq,true_and,orbit_point q hj,orbit_point w hj,
      f,smul_zero,add_zero,add_sub_cancel_left,sub_zero] at h
    rcases sq_eq_one_iff.mp js with rfl|rfl <;> simpa using h.symm
  let p' := if swap u then q⁻¹ else q
  have eq : LensLattice.lattice p' = LensLattice.lattice w := by
    unfold p'
    split
    · next h =>
      rw [← LensLattice.flip_map]
      simp only [h,flipPlane,↓reduceIte] at e
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (e y).mp hy
      intro hz
      have i : LensLattice.flip (LensLattice.flip z) = z := by simp [LensLattice.flip]
      exact ⟨_,(e _).mpr (by rwa [i]),i⟩
    · next h =>
      ext z
      simpa [flipPlane,h] using e z
  have hm := (LensLattice.admissible p').2.1
  have hn := (LensLattice.admissible w).2.1
  rw [eq] at hm
  have mn := hm.symm.trans hn
  subst n
  exact ⟨rfl,heq_of_eq ((LensLattice.identity_iff p' w).mp eq)⟩

theorem varying_labels (ha : Twisted a) (hb : Twisted b) (vary : Varying a)
    (loc : Local a b φ) (src : Complete φ X Y) :
    m = n ∧ a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
      HEq w (if swap u then q⁻¹ else q) := by
  obtain ⟨kk,V,R,j,u,p,js,sg,same,form⟩ := varying_leaf ha hb vary loc src
  have e := form 0 (by constructor <;> norm_num)
  simp only [mul_zero] at e
  obtain ⟨mn,lab⟩ := label src js e
  exact ⟨mn,kk,u,sg,same,lab⟩

#print axioms varying_leaf
#print axioms label
#print axioms varying_labels
end PC3461.Throat
end
