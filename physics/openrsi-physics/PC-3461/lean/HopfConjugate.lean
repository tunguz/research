import HopfAction

/- A bijective continuous map preserving the orbit partition in both
directions conjugates each deck transformation to a single deck
transformation, independently of the choice of sphere point. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Cone
open Global LensTorus

theorem connected : ConnectedSpace S3 := by
  let F := fun z : ↥Global.I × Torus => toroidal (z.1.val,z.2)
  have surj : Function.Surjective F :=
    fun z => ⟨(⟨coord z,coord_mem z⟩,bearings z),bearings_right z⟩
  have cont : Continuous F := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    have e : Subtype.val ∘ F = fun z => rotate z.2 (radii z.1.val) := by
      funext z
      change rotate z.2 (initial z.1.val).val = _
      rw [initial_val z.1.property]
    rw [e]
    unfold rotate radii
    fun_prop
  let : ConnectedSpace ↥Global.I :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1:ℝ) ≤ 1))
  exact surj.connectedSpace cont

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem conjugate {q : (ZMod n)ˣ} {w : (ZMod m)ˣ} {T : S3 → S3}
    (ct : Continuous T) (bt : Function.Bijective T)
    (orbits : ∀ z y, orbit q z = orbit q y ↔ orbit w (T z) = orbit w (T y)) :
    n = m ∧ ∀ θ : deck q, ∃ φ : deck w, ∀ z, rotateS φ.val (T z) = T (rotateS θ.val z) := by
  have step (z : S3) (θ : deck q) : ∃ φ : deck w, rotateS φ.val (T z) = T (rotateS θ.val z) := by
    obtain ⟨φ,hφ,e⟩ := (orbit_eq w _ _).mp
      ((orbits z _).mp ((orbit_eq q _ _).mpr ⟨θ.val,θ.property,rfl⟩))
    exact ⟨⟨φ,hφ⟩,e⟩
  choose d eq using step
  let p := initial 0
  have bij : Function.Bijective (d p) := by
    constructor
    · intro θ ψ e
      have et := eq p θ
      rw [e,eq] at et
      exact deck_free q p p.property (congrArg Subtype.val (bt.1 et.symm))
    intro φ
    obtain ⟨y,hy⟩ := bt.2 (rotateS φ.val (T p))
    obtain ⟨θ,hθ,e⟩ := (orbit_eq q p y).mp ((orbits p y).mpr
      ((orbit_eq w _ _).mpr ⟨φ.val,φ.property,hy.symm⟩))
    have et := (eq p ⟨θ,hθ⟩).trans ((congrArg T e).trans hy)
    exact ⟨⟨θ,hθ⟩,deck_free w (T p) (T p).property (congrArg Subtype.val et)⟩
  refine ⟨(order q).symm.trans ((Nat.card_congr (Equiv.ofBijective (d p) bij)).trans (order w)),?_⟩
  intro θ
  have lc : IsLocallyConstant (fun z => d z θ) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have ev : ∀ᶠ y in 𝓝 z, ∀ φ : deck w, φ ≠ d z θ → rotateS φ.val (T y) ≠ T (rotateS θ.val y) := by
      refine Filter.eventually_all.mpr (fun φ => ?_)
      by_cases e : φ = d z θ
      · exact Eventually.of_forall (fun _ ne => (ne e).elim)
      have neq : rotateS φ.val (T z) ≠ T (rotateS θ.val z) := fun he =>
        e (deck_free w (T z) (T z).property (congrArg Subtype.val (he.trans (eq z θ).symm)))
      have cl : Continuous (fun y => rotateS φ.val (T y)) := (continuous_const_vadd φ.val).comp ct
      have cr : Continuous (fun y => T (rotateS θ.val y)) := ct.comp (continuous_const_vadd θ.val)
      exact ((isOpen_ne_fun cl cr).eventually_mem neq).mono (fun _ h _ => h)
    filter_upwards [ev] with y hy
    by_contra ne
    exact hy _ ne (eq y θ)
  let := connected
  refine ⟨d p θ,fun z => ?_⟩
  have e : d p θ = d z θ := lc.apply_eq_of_preconnectedSpace p z
  rw [e,eq]

#print axioms connected
#print axioms conjugate
end PC3461.Cone
end
