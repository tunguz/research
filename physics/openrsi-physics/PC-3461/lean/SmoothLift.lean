import LiftData
import NonhomResult
import ConeResult

/- In both cases the sphere map has an ambient smooth representative.
This gives ordinary smoothness across both axis circles without any
choice of argument function at a zero complex coordinate. -/
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace PC3461.Global
open LensTorus

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}
  {φ : Spacetime q ≃ₜ Spacetime w} {a b : Space}

theorem exchange_smooth (sw : Bool) (θ : Torus) :
    ∃ L : (ℂ × ℂ) → (ℂ × ℂ), ContDiff ℝ ∞ L ∧
      ∀ z : S3, L z.val = (rotateS θ (exchange sw z)).val := by
  have rot : ContDiff ℝ ∞ (rotate θ) := by unfold rotate; fun_prop
  cases sw
  · exact ⟨rotate θ,rot,fun _ => rfl⟩
  have ref : ContDiff ℝ ∞ reflect := by
    exact (Complex.conjCLE.contDiff.comp contDiff_snd).prodMk
      (Complex.conjCLE.contDiff.comp contDiff_fst)
  exact ⟨_,rot.comp ref,fun _ => rfl⟩

theorem action_smooth {j : ℝ} {U : Cone.Endo} (h : Cone.Unitary U j) :
    ∃ L : (ℂ × ℂ) → (ℂ × ℂ), ContDiff ℝ ∞ L ∧
      ∀ z : S3, L z.val = (Cone.action U h z).val := by
  have ch : ContDiff ℝ ∞ Cone.change :=
    contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)
  exact ⟨_,ch.comp (U.contDiff.comp ch),fun _ => rfl⟩

theorem Overlap.smoothLift (ha : Twisted a) (hb : Twisted b)
    (eq : Overlap a b (projection a q) (projection b w) φ) : SmoothLift (q := q) (w := w) φ := by
  by_cases hv : Varying a
  · obtain ⟨_,_,c,d,u,θ,_,_,_,_,form⟩ := Nonhom.normal ha hb hv eq
    obtain ⟨L,cl,rep⟩ := exchange_smooth (swap u) θ
    exact ⟨c,d,fun z => rotateS θ (exchange (swap u) z),L,cl,rep,form⟩
  obtain ⟨_,ma,mb⟩ := Cone.constant_pair ha hb hv eq
  obtain ⟨c,d,_,U,h,_,form⟩ := Cone.normal ha hb ma mb eq
  obtain ⟨L,cl,rep⟩ := action_smooth h
  exact ⟨c,d,Cone.action U h,L,cl,rep,form⟩

#print axioms exchange_smooth
#print axioms action_smooth
#print axioms Overlap.smoothLift
end PC3461.Global
end
