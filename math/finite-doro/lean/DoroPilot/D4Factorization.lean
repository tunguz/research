import DoroPilot.D4RecognitionPairs

/-!
# The two graph-reflection centralizers factor the whole projective group

The Paige loop is a product of its involutions. In a triality group, a
translation of order dividing two belongs to the reflection centralizer.
These translations suffice to move between all cosets of another reflection
centralizer. This proves factorization over any field without group orders.
-/

namespace Doro.D4

variable {B L : Type*} [Group B] [Mul L] [One L] {r s : MulAut B}

/-- Factorization from length two in the associated translation loop. -/
theorem fixed_factorization_of_two_involutions (T : AutomorphismTriality r s)
    (f : L → B) (one : f 1 = 1)
    (range : Set.range f = Set.range (fun x => x⁻¹ * s x))
    (mul : ∀ x y, f (x*y) = (r (f x))⁻¹ * f y * (r (r (f x)))⁻¹)
    (two : ∀ z : L, ∃ a b, a*a = 1 ∧ b*b = 1 ∧ a*b = z) (x : B) :
    ∃ a ∈ fixedGroup s, ∃ b ∈ fixedGroup (s * r), x = a*b := by
  have inv (a : L) : s (f a) = (f a)⁻¹ := by
    obtain ⟨g,hg⟩ := range ▸ (Set.mem_range_self (f := f) a)
    change g⁻¹ * s g = f a at hg
    rw [← hg, map_mul, map_inv, T.square, mul_inv_rev, inv_inv]
  have norm (a : L) : f a * r (f a) * r (r (f a)) = 1 := by
    obtain ⟨g,hg⟩ := range ▸ (Set.mem_range_self (f := f) a)
    rw [← hg]
    exact T.norm g
  have invol (a : L) (ha : a*a = 1) : (f a)⁻¹ = f a := by
    have h := mul a a
    rw [ha, one] at h
    have eq : f a = r (f a) * r (r (f a)) := by
      calc
        _ = r (f a) * ((r (f a))⁻¹ * f a * (r (r (f a)))⁻¹) * r (r (f a)) := by group
        _ = _ := by rw [← h, mul_one]
    exact (inv_eq_of_mul_eq_one_right (by simpa only [mul_assoc] using norm a)).trans eq.symm
  have flip (g : B) : s (r (r g)) = r (s g) := by
    have h : s (r (r g)) = (r * s * r⁻¹) (r g) := by rw [rotate_reflection T]; rfl
    simpa using h
  let y := r (r x⁻¹)
  have hy : (y⁻¹ * s y)⁻¹ ∈ Set.range f := by
    rw [range]
    exact ⟨s y, by simp [T.square]⟩
  obtain ⟨z, hz⟩ := hy
  obtain ⟨a,b,ha,hb,rfl⟩ := two z
  let d := f b * f a
  have sd : s d = d := by simp only [d,map_mul,inv,invol a ha,invol b hb]
  have aux : (r (f b))⁻¹ * r (r (f b)) = f b := by
    have h : r (r (f b)) = (f b * r (f b))⁻¹ :=
      eq_inv_of_mul_eq_one_right (norm b)
    have e : (r (f b))⁻¹ = r (f b) := by rw [← map_inv, invol b hb]
    rw [h, mul_inv_rev, invol b hb]
    nth_rw 2 [e]
    rw [inv_mul_cancel_left]
  let v := r (r d)
  have tr : y⁻¹ * s y = v⁻¹ * s v := by
    apply inv_injective
    rw [← hz, mul, mul_inv_rev, inv_inv]
    change _ = (s (r (r d)))⁻¹ * r (r d)
    rw [flip, sd]
    calc
      _ = (r (f a))⁻¹ * ((r (f b))⁻¹ * r (r (f b))) * r (r (f a)) := by
        have e : (r (r (f a)))⁻¹ = r (r (f a)) := by rw [← map_inv, ← map_inv, invol a ha]
        rw [aux, e]
      _ = _ := by simp only [d,map_mul,mul_inv_rev,mul_assoc]
  have hK : y * v⁻¹ ∈ fixedGroup s := by
    rw [mem_fixedGroup, map_mul, map_inv]
    calc
      _ = y * (y⁻¹ * s y) * (s v)⁻¹ := by group
      _ = _ := by rw [tr]; group
  have hr : r (y * v⁻¹) ∈ fixedGroup (s*r) := by
    rw [mem_fixedGroup, MulAut.mul_apply, flip, mem_fixedGroup.mp hK]
  refine ⟨d⁻¹, (fixedGroup s).inv_mem sd, (r (y * v⁻¹))⁻¹,
    (fixedGroup (s*r)).inv_mem hr, ?_⟩
  have ry : r y = x⁻¹ := T.cube _
  have rv : r v = d := T.cube _
  rw [map_mul, map_inv, ry, rv]
  group

/-- The two graph-reflection centralizers multiply onto the whole group over
every field, including characteristic two. -/
theorem graph_fixed_factorization (F : Type*) [Field F] (x : Projective F) :
    ∃ a ∈ fixedGroup (graphReflection F), ∃ b ∈ fixedGroup (graphReflection F * graphRotation F),
      x = a*b := by
  obtain ⟨T, f, -, one, range, mul⟩ :=
    (graphTriality_paige F).choose_spec.choose_spec.2.2
  exact fixed_factorization_of_two_involutions T f one range mul Zorn.paige_two_involutions x

end Doro.D4
