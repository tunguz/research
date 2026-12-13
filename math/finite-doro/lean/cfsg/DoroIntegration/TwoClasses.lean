import DoroIntegration.Screen

/-! Three successive iterates of an involution force a repeated class. -/

namespace Doro.Imported

variable {B : Type} [Group B]

theorem entry_of_two_classes (h : ∀ a b c : B, orderOf a = 2 → orderOf b = 2 →
    orderOf c = 2 → IsConj a b ∨ IsConj a c ∨ IsConj b c) : Entry B := by
  right
  intro r _ hr _ t ht
  have hc : r (r (r t)) = t := DFunLike.congr_fun hr t
  rcases h t (r t) (r (r t)) ht (by rwa [r.orderOf_eq])
      (by rwa [r.orderOf_eq, r.orderOf_eq]) with u | u | u
  · exact u.symm
  · have d : IsConj (r t) (r (r (r t))) := r.toMonoidHom.map_isConj u
    rwa [hc] at d
  · have d : IsConj (r.symm (r (r t))) (r.symm (r t)) := r.symm.toMonoidHom.map_isConj u.symm
    rwa [r.symm_apply_apply, r.symm_apply_apply] at d

end Doro.Imported
