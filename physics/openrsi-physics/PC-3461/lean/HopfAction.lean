import ConeForm

/- Transport a unitary or antiunitary real linear map back to the
original sphere coordinates. -/
open Set Filter Topology
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Cone
open Global Hopf

def change (p : C) : C := (p.1,conj p.2)

@[simp] theorem change_change (p : C) : change (change p) = p := by simp [change]

theorem change_cont : Continuous change := by unfold change; fun_prop
theorem change_inj : Function.Injective change := Function.Involutive.injective change_change
@[simp] theorem change_norm (p : C) : normSq (change p) = normSq p := by simp [change,normSq]

variable {j : ℝ}

def action (M : Endo) (h : Unitary M j) (p : S3) : S3 :=
  ⟨change (M (change p)),by
    change normSq (change (M (change p))) = 1
    rw [change_norm,h.length,change_norm]
    exact p.property⟩

variable {M : Endo}

theorem action_val (M : Endo) (h : Unitary M j) (p : S3) :
    (action M h p).val = ((M (p.val.1,conj p.val.2)).1,conj (M (p.val.1,conj p.val.2)).2) := rfl

theorem action_change (M : Endo) (h : Unitary M j) (p : S3) :
    change (action M h p) = M (change p) := change_change _

theorem action_cont (M : Endo) (h : Unitary M j) : Continuous (action M h) :=
  (change_cont.comp (M.continuous.comp (change_cont.comp continuous_subtype_val))).subtype_mk _

theorem action_bijective (M : Endo) (h : Unitary M j) : Function.Bijective (action M h) := by
  constructor
  · intro z y e
    have ef := congrArg (fun p : S3 => change p) e
    simp only [action_change] at ef
    exact Subtype.ext (change_inj (h.bijective.1 ef))
  intro y
  obtain ⟨x,hx⟩ := h.bijective.2 (change y)
  have hv : change x ∈ LensTorus.Sphere := by
    change normSq (change x) = 1
    rw [change_norm,← h.length,hx,change_norm]
    exact y.property
  refine ⟨⟨_,hv⟩, Subtype.ext (change_inj ?_)⟩
  rw [action_change]
  exact (congrArg M (change_change x)).trans hx

#print axioms action_val
#print axioms action_cont
#print axioms action_bijective
end PC3461.Cone
end
