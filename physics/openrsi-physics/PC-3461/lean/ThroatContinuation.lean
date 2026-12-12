import ThroatPatch

/- Agreement with the proposed motion as a germ is locally constant
on the candidate's regular locus. At a point of equality the actual
target is regular as well, so its own germ is available for comparison. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Throat
open Global AdSGeometry Cone

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {a b : Space} {x : E} {X Y μ V R j V' R' k : ℝ} {φ : Map q w}
  {U N : Endo}

theorem determine (ha : Twisted a) (ma : Homogeneous a.K μ a.G a.P a.Q)
    (hx : x ∈ band) {h : Unitary U j} {g : Unitary N k}
    (eq : predicted a w V R U h =ᶠ[𝓝 x] predicted a w V' R' N g) :
    predicted a w V R U h = predicted a w V' R' N g := by
  have e := eq.self_of_nhds
  have l : V = V' := congrArg Prod.fst e
  have r : R = R' := congrArg (fun z => z.2.1) e
  have d := Cone.unique (w:=w) ha ma hx h g
    (eq.mono (fun _ ey => congrArg (fun z => z.2.2) ey))
  funext y
  exact Prod.ext l (Prod.ext r (congrFun d _))

theorem propagate (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K μ a.G a.P a.Q) (mb : Homogeneous b.K μ b.G b.P b.Q)
    (loc : Local a b φ) (src : Complete φ X Y) (hx : x ∈ band)
    {h : Unitary U j} (reg : observed a φ X Y x ∈ projection b w '' band)
    (match₀ : observed a φ X Y =ᶠ[𝓝 x] predicted a w V R U h) :
    EqOn (observed a φ X Y) (predicted a w V R U h) band := by
  let A := observed a φ X Y
  let B := predicted a w V R U h
  let S := Good a b w U h
  have gr (y) (hy : y ∈ S) : B y ∈ projection b w '' band :=
    (regular_iff b hb w _ (v y) (r y) V R).mp hy.2
  have sx : x ∈ S := by
    rw [match₀.self_of_nhds] at reg
    exact ⟨hx,(regular_iff b hb w _ V R (v x) (r x)).mp reg⟩
  have con := regular_connected ha hb w h
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp con.1
  let L (z : S) := A =ᶠ[𝓝 z.val] B
  have lc : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have c : ContinuousAt ((↑) : S → E) z := continuous_subtype_val.continuousAt
    by_cases e : A z = B z
    · obtain ⟨V',R',k,N,g,_,ep⟩ := patch ha hb ma mb loc src z.property.1
        (show A z ∈ projection b w '' band by rw [e]; exact gr _ z.property)
      filter_upwards [c.eventually ep.eventually_nhds] with y ey
      apply propext
      constructor
      · intro hy
        have d := determine ha ma y.property.1 ((show A =ᶠ[𝓝 y.val] B from hy).symm.trans ey)
        exact ep.trans (EventuallyEq.of_eq d.symm)
      intro hz
      have d := determine ha ma z.property.1 ((show A =ᶠ[𝓝 z.val] B from hz).symm.trans ep)
      exact EventuallyEq.trans ey (EventuallyEq.of_eq d.symm)
    have ne : ∀ᶠ y in 𝓝 z.val, A y ≠ B y :=
      ((observed_cont src a z.property.1).prodMk_nhds
        (predicted_cont a w V R U h z.property.1)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
          (show (A z,B z) ∈ {p : Spacetime w × Spacetime w | p.1 ≠ p.2} from e))
    filter_upwards [c.eventually ne] with y ey
    exact propext ⟨fun hy => (ey (show A =ᶠ[𝓝 y.val] B from hy).self_of_nhds).elim,
      fun hz => (e (show A =ᶠ[𝓝 z.val] B from hz).self_of_nhds).elim⟩
  have same : EqOn A B S := by
    intro y hy
    have step : L ⟨y,hy⟩ := (lc.apply_eq_of_preconnectedSpace _ ⟨x,sx⟩).symm ▸
      (show L ⟨x,sx⟩ from match₀)
    exact (show A =ᶠ[𝓝 y] B from step).self_of_nhds
  exact same.of_subset_closure (fun _ hy => (observed_cont src a hy).continuousWithinAt)
    (fun _ hy => (predicted_cont a w V R U h hy).continuousWithinAt) (fun _ hy => hy.1) con.2

theorem extend (ha : Twisted a) (src : Complete φ X Y) {h : Unitary U j}
    (agree : EqOn (observed a φ X Y) (predicted a w V R U h) band) (z : S3) :
    φ (X,Y,orbit q z) = (V,R,descend w U h z) := by
  obtain ⟨p,hp⟩ := point_surj z
  let F := fun t => φ (X,Y,orbit q (point t p))
  let G := fun t => (V,R,descend w U h (point t p))
  have cf : ContinuousOn F I := φ.continuousOn.comp
    (continuousOn_const.prodMk (continuousOn_const.prodMk
      ((orbit_cont q).comp_continuousOn (point_cont p)))) (fun _ _ => src _)
  have cg : ContinuousOn G I := continuousOn_const.prodMk
    (continuousOn_const.prodMk (((orbit_cont w).comp (action_cont U h)).comp_continuousOn
      (point_cont p)))
  have onJ : EqOn F G J := by
    intro t ht
    have eh := agree (x := pack a X Y t p) (by change AdSGeometry.X _ ∈ J; rwa [pack_X])
    simp only [observed,predicted,ang,pack_X,phase_pack ha] at eh
    exact eh
  have e := onJ.of_subset_closure cf cg Ioo_subset_Icc_self
    (by rw [show closure J = I from closure_Ioo (by norm_num)]) (coord_mem z)
  simpa only [F,G,hp] using e

#print axioms determine
#print axioms propagate
#print axioms extend
end PC3461.Throat
end
