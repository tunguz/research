import OrbitBasis

/- The chosen primitive generators for the effective torus may
have either sign. The regular metric fixes the signed pair in the
adapted Killing frame, and hence the unit label in that order. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global AdSGeometry

variable {P Q P' Q' : Rod} {B : Basis} {Λ a b : ℝ} {d : OrbitData}

private theorem orient {u : Plane} (e : B (vector P) = u ∨ B (vector P) = -u) :
    ∃ P', (P'=P ∨ P' = -P) ∧ B (vector P') = u := by
  rcases e with e|e
  · exact ⟨P,Or.inl rfl,e⟩
  exact ⟨-P,Or.inr rfl,by rw [show vector (-P) = -vector P by simp [vector],map_neg,e,neg_neg]⟩

private theorem coprime (e : P'=P ∨ P' = -P) (h : IsCoprime P.1 P.2) :
    IsCoprime P'.1 P'.2 := by
  rcases e with rfl|rfl
  · exact h
  exact h.neg_left.neg_right

private theorem circle_eq (e : P'=P ∨ P' = -P) (t : Torus) :
    (∃ s, circle P s = t) ↔ ∃ s, circle P' s = t := by
  rcases e with rfl|rfl
  · rfl
  constructor <;> rintro ⟨s,rfl⟩ <;> exact ⟨-s,by simp [circle]⟩

private theorem order_eq (ep : P'=P ∨ P' = -P) (eq : Q'=Q ∨ Q' = -Q) :
    (det P Q).natAbs = (det P' Q').natAbs := by
  have a (U V : Rod) : det (-U) V = -det U V := by simp [det]; ring
  have b (U V : Rod) : det U (-V) = -det U V := by simp [det]; ring
  rcases ep with rfl|rfl <;> rcases eq with rfl|rfl <;> simp [a,b]

theorem area (B : Basis) (P Q : Rod) :
    LensRods.area (B (vector P)) (B (vector Q)) =
      (det P Q : ℝ)*LensRods.area (B (1,0)) (B (0,1)) := by
  have e (U : Rod) : vector U = (U.1:ℝ) • ((1,0) : ℝ × ℝ)+(U.2:ℝ) • ((0,1) : ℝ × ℝ) := by
    simp [vector]
  rw [e P,e Q,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp [LensRods.area,det]
  ring

theorem independent (p : Norm.Frame Λ a b d)
    (hp : B (vector P) = p.rod 1) (hq : B (vector Q) = p.rod (-1)) :
    det P Q ≠ 0 := by
  intro h
  have e := area (B.trans p.angles) P Q
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hp,hq,Norm.Frame.rod,Norm.Frame.rod,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,h,Int.cast_zero,zero_mul] at e
  exact (Disk.twisting p.twisted).det.ne' e

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

theorem signed_data (h : Diagram P Q H) (p : Norm.Frame Λ a b d)
    (hl : RegularAxis a b a d (B (vector P))) (hr : RegularAxis a b b d (B (vector Q))) :
    ∃ (P' Q' : Rod) (s : Slice P' Q' H), s.path = h.path ∧
      (det P Q).natAbs = (det P' Q').natAbs ∧ B (vector P') = p.rod 1 ∧
      B (vector Q') = p.rod (-1) ∧
        (P'=P ∨ P' = -P) ∧ (Q'=Q ∨ Q' = -Q) := by
  obtain ⟨P',eP,hp⟩ := orient (P := P) (B := B) (p.primitive (s := 1) (by norm_num) _
    (by rwa [Norm.Frame.first]))
  obtain ⟨Q',eQ,hq⟩ := orient (P := Q) (B := B) (p.primitive (s := -1) (by norm_num) _
    (by rwa [neg_neg,p.last]))
  let k : Diagram P' Q' H :=
    { prim₁ := coprime eP h.prim₁
      prim₂ := coprime eQ h.prim₂
      path := h.path
      cont := h.cont
      meets := h.meets
      separates := h.separates
      interior := h.interior
      left := fun x hx t => (h.left x hx t).trans (circle_eq eP t)
      right := fun x hx t => (h.right x hx t).trans (circle_eq eQ t) }
  exact ⟨P',Q',⟨k,independent p hp hq⟩,rfl,order_eq eP eQ,hp,hq,eP,eQ⟩

theorem signed (h : Diagram P Q H) (p : Norm.Frame Λ a b d)
    (hl : RegularAxis a b a d (B (vector P))) (hr : RegularAxis a b b d (B (vector Q))) :
    ∃ (P' Q' : Rod) (s : Slice P' Q' H), s.path = h.path ∧
      (det P Q).natAbs = (det P' Q').natAbs ∧ B (vector P') = p.rod 1 ∧
      B (vector Q') = p.rod (-1) := by
  obtain ⟨P',Q',s,r,o,u,v,_⟩ := signed_data h p hl hr
  exact ⟨P',Q',s,r,o,u,v⟩

variable [T2Space H] [ContinuousVAdd Torus H]

/-- In the given effective torus basis and with the given orbit path,
the regular primitive axes determine both the period group and the
projection from the original angular coordinates. -/
theorem framed (h : Diagram P Q H) (hl : RegularAxis a b a d (B (vector P)))
    (hr : RegularAxis a b b d (B (vector Q))) (neg : Λ < 0)
    (reg : RegularSphericalData a b d) (vac : VacuumEquations Λ a b d) :
    ∃ (p : Norm.Frame Λ a b d) (n : ℕ) (_ : NeZero n) (q : (ZMod n)ˣ) (F : H ≃ₜ Horizon q),
      (det P Q).natAbs = n ∧ angularLattice B = p.periods q ∧
      Full p.space ∧ Twisted p.space ∧
      (∀ x, ξ x ∈ Ioo a b → ∀ y z, p.space.chart.g (p.change x)
        (D p.change x y) (D p.change x z) = -Λ*Norm.metric d p.c x y z) ∧
      ∀ V R (x : Segment) z,
        spacetime p F (V,R,LensLattice.reduce z +ᵥ h.path x) =
          p.project q (shift (V,R,Norm.Frame.φ a b x.val,0,0) (B z)) := by
  obtain ⟨p⟩ := Norm.exists_frame neg reg vac
  obtain ⟨P',Q',s,es,eo,hp,hq⟩ := signed h p hl hr
  obtain ⟨n,nz,en,q,⟨_,lat,F,g⟩,_⟩ := classify s
  rw [← es]
  exact ⟨p,n,nz,q,F,eo.trans en,lattice_eq p hp hq s.independent lat,p.full,p.twisted,
    fun _ hx => p.pullback hx,transfer p g hp hq⟩

#print axioms area
#print axioms independent
#print axioms signed_data
#print axioms signed
#print axioms framed
end PC3461.Orbit
end
