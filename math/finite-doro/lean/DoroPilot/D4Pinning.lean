import DoroPilot.D4Vectors

/-!
# Generation by the pinned simple roots of D₄

The four Chevalley root subgroups and their negatives generate the elementary matrix group.
The certificate below is a list of elementary matrix commutators. Each identity is
checked entrywise over an arbitrary field.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

private theorem negative_pair (i j : Fin 8) (t : F) :
    root (mate j) (mate i) t = root i j (-t) := by
  apply Subtype.ext
  ext x k
  change step (mate j) (mate i) t x k = step i j (-t) x k
  have hv (a : Fin 8) : (mate a).val % 4 = a.val % 4 := by fin_cases a <;> rfl
  by_cases h : i.val % 4 = j.val % 4
  · simp only [step,hv,if_pos h,if_pos h.symm]
  · have ne : mate j ≠ i := fun e => h ((congrArg (fun a : Fin 8 => a.val % 4) e).symm.trans (hv j))
    by_cases e : k = i <;> by_cases f : k = mate j <;>
      simp [step,h,Ne.symm h,hv,mate_mate,e,f,ne,Ne.symm ne] <;> ring

private theorem root_diagonal (i j : Fin 8) (t : F) (h : i.val % 4 = j.val % 4) :
    root i j t = 1 := by apply Subtype.ext; ext x; exact congrFun (by simp [step,h] : step i j t x = x) _

private theorem comm_mem {E : Type*} [Group E] {H : Subgroup E} {a b : E}
    (ha : a ∈ H) (hb : b ∈ H) : a * b * a⁻¹ * b⁻¹ ∈ H :=
  H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

private theorem root_mem_of_comm {H : Subgroup (elementary F)} {i j k l m n : Fin 8}
    (ha : ∀ t, root i j t ∈ H) (hb : ∀ t, root k l t ∈ H)
    (eqn : ∀ t (v : Vector F), step i j t (step k l 1 (step i j (-t) (step k l (-1) v))) =
      step m n t v) : ∀ t, root m n t ∈ H := by
  intro t
  have hw : root i j t * root k l 1 * (root i j t)⁻¹ * (root k l 1)⁻¹ = root m n t := by
    apply Subtype.ext; exact Equiv.ext (eqn t)
  rw [← hw]
  exact comm_mem (ha t) (hb 1)

local macro "check_root_commutator" : tactic =>
  `(tactic| (intro t v; funext i; fin_cases i <;>
     simp [step,mate,Fin.reduceFinMk] <;> ring))

set_option maxHeartbeats 2000000 in
theorem closure_pinRoots (F : Type*) [Field F] :
    Subgroup.closure {g : elementary F | ∃ n o t, g = pinRoot n o t} = ⊤ := by
  let H := Subgroup.closure {g : elementary F | ∃ n o t, g = pinRoot n o t}
  have h12 (t : F) : root 1 2 t ∈ H :=
    Subgroup.subset_closure ⟨.central, false, t, rfl⟩
  have h21 (t : F) : root 2 1 t ∈ H :=
    Subgroup.subset_closure ⟨.central, true, t, rfl⟩
  have h27 (t : F) : root 2 7 t ∈ H :=
    Subgroup.subset_closure ⟨.a, false, t, rfl⟩
  have h72 (t : F) : root 7 2 t ∈ H :=
    Subgroup.subset_closure ⟨.a, true, t, rfl⟩
  have h54 (t : F) : root 5 4 t ∈ H :=
    Subgroup.subset_closure ⟨.b, false, t, rfl⟩
  have h45 (t : F) : root 4 5 t ∈ H :=
    Subgroup.subset_closure ⟨.b, true, t, rfl⟩
  have h41 (t : F) : root 4 1 t ∈ H :=
    Subgroup.subset_closure ⟨.c, false, t, rfl⟩
  have h14 (t : F) : root 1 4 t ∈ H :=
    Subgroup.subset_closure ⟨.c, true, t, rfl⟩
  have h65 (t : F) : root 6 5 t ∈ H :=
    (negative_pair 1 2 t) ▸ h12 (-t)
  have h56 (t : F) : root 5 6 t ∈ H :=
    (negative_pair 2 1 t) ▸ h21 (-t)
  have h36 (t : F) : root 3 6 t ∈ H :=
    (negative_pair 2 7 t) ▸ h27 (-t)
  have h63 (t : F) : root 6 3 t ∈ H :=
    (negative_pair 7 2 t) ▸ h72 (-t)
  have h01 (t : F) : root 0 1 t ∈ H :=
    (negative_pair 5 4 t) ▸ h54 (-t)
  have h10 (t : F) : root 1 0 t ∈ H :=
    (negative_pair 4 5 t) ▸ h45 (-t)
  have h50 (t : F) : root 5 0 t ∈ H :=
    (negative_pair 4 1 t) ▸ h41 (-t)
  have h05 (t : F) : root 0 5 t ∈ H :=
    (negative_pair 1 4 t) ▸ h14 (-t)
  have h17 (t : F) : root 1 7 t ∈ H :=
    root_mem_of_comm h12 h27 (by check_root_commutator) t
  have h02 (t : F) : root 0 2 t ∈ H :=
    root_mem_of_comm h12 h54 (by check_root_commutator) t
  have h60 (t : F) : root 6 0 t ∈ H :=
    root_mem_of_comm h12 h41 (by check_root_commutator) t
  have h35 (t : F) : root 3 5 t ∈ H :=
    root_mem_of_comm h12 h36 (by check_root_commutator) t
  have h64 (t : F) : root 6 4 t ∈ H :=
    root_mem_of_comm h12 h01 (by check_root_commutator) t
  have h42 (t : F) : root 4 2 t ∈ H :=
    root_mem_of_comm h12 h50 (by check_root_commutator) t
  have h53 (t : F) : root 5 3 t ∈ H :=
    root_mem_of_comm h21 h72 (by check_root_commutator) t
  have h46 (t : F) : root 4 6 t ∈ H :=
    root_mem_of_comm h21 h45 (by check_root_commutator) t
  have h24 (t : F) : root 2 4 t ∈ H :=
    root_mem_of_comm h21 h14 (by check_root_commutator) t
  have h71 (t : F) : root 7 1 t ∈ H :=
    root_mem_of_comm h21 h63 (by check_root_commutator) t
  have h20 (t : F) : root 2 0 t ∈ H :=
    root_mem_of_comm h21 h10 (by check_root_commutator) t
  have h06 (t : F) : root 0 6 t ∈ H :=
    root_mem_of_comm h21 h05 (by check_root_commutator) t
  have h34 (t : F) : root 3 4 t ∈ H :=
    root_mem_of_comm h27 h02 (by check_root_commutator) t
  have h47 (t : F) : root 4 7 t ∈ H :=
    root_mem_of_comm h27 h60 (by check_root_commutator) t
  have h07 (t : F) : root 0 7 t ∈ H :=
    root_mem_of_comm h27 h64 (by check_root_commutator) t
  have h30 (t : F) : root 3 0 t ∈ H :=
    root_mem_of_comm h27 h42 (by check_root_commutator) t
  have h43 (t : F) : root 4 3 t ∈ H :=
    root_mem_of_comm h72 h46 (by check_root_commutator) t
  have h74 (t : F) : root 7 4 t ∈ H :=
    root_mem_of_comm h72 h24 (by check_root_commutator) t
  have h70 (t : F) : root 7 0 t ∈ H :=
    root_mem_of_comm h72 h20 (by check_root_commutator) t
  have h03 (t : F) : root 0 3 t ∈ H :=
    root_mem_of_comm h72 h06 (by check_root_commutator) t
  have h61 (t : F) : root 6 1 t ∈ H :=
    root_mem_of_comm h54 h60 (by check_root_commutator) t
  have h52 (t : F) : root 5 2 t ∈ H :=
    root_mem_of_comm h54 h42 (by check_root_commutator) t
  have h57 (t : F) : root 5 7 t ∈ H :=
    root_mem_of_comm h54 h47 (by check_root_commutator) t
  have h31 (t : F) : root 3 1 t ∈ H :=
    root_mem_of_comm h54 h30 (by check_root_commutator) t
  have h16 (t : F) : root 1 6 t ∈ H :=
    root_mem_of_comm h45 h24 (by check_root_commutator) t
  have h25 (t : F) : root 2 5 t ∈ H :=
    root_mem_of_comm h45 h06 (by check_root_commutator) t
  have h13 (t : F) : root 1 3 t ∈ H :=
    root_mem_of_comm h45 h74 (by check_root_commutator) t
  have h75 (t : F) : root 7 5 t ∈ H :=
    root_mem_of_comm h45 h03 (by check_root_commutator) t
  have h67 (t : F) : root 6 7 t ∈ H :=
    root_mem_of_comm h65 h57 (by check_root_commutator) t
  have h32 (t : F) : root 3 2 t ∈ H :=
    root_mem_of_comm h65 h31 (by check_root_commutator) t
  have h76 (t : F) : root 7 6 t ∈ H :=
    root_mem_of_comm h56 h13 (by check_root_commutator) t
  have h23 (t : F) : root 2 3 t ∈ H :=
    root_mem_of_comm h56 h75 (by check_root_commutator) t
  have allRoots (i j : Fin 8) (t : F) : root i j t ∈ H := by
    fin_cases i <;> fin_cases j
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h01 t
    · exact h02 t
    · exact h03 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h05 t
    · exact h06 t
    · exact h07 t
    · exact h10 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h12 t
    · exact h13 t
    · exact h14 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h16 t
    · exact h17 t
    · exact h20 t
    · exact h21 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h23 t
    · exact h24 t
    · exact h25 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h27 t
    · exact h30 t
    · exact h31 t
    · exact h32 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h34 t
    · exact h35 t
    · exact h36 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h41 t
    · exact h42 t
    · exact h43 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h45 t
    · exact h46 t
    · exact h47 t
    · exact h50 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h52 t
    · exact h53 t
    · exact h54 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h56 t
    · exact h57 t
    · exact h60 t
    · exact h61 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h63 t
    · exact h64 t
    · exact h65 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h67 t
    · exact h70 t
    · exact h71 t
    · exact h72 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
    · exact h74 t
    · exact h75 t
    · exact h76 t
    · rw [root_diagonal _ _ _ (by decide)]; exact H.one_mem
  apply top_unique
  intro g _
  have hm : elementary F ≤ H.map (elementary F).subtype := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i,j,t,rfl⟩
    exact ⟨root i j t, allRoots i j t, rfl⟩
  obtain ⟨b,hb,he⟩ := hm g.property
  exact (Subtype.ext he : b = g) ▸ hb

end Doro.D4
