import Turns.ReversalWalkEnumerate
import Turns.ReversalPolesWeights
import Turns.ReversalPolesChartWeight

/-!
# Deterministic finite projections of a homogeneous trace

The exponent of a single dummy indeterminate lives in a finite cyclic group.
Each projected coefficient is a sum over the corresponding fibre of the
linear form. Injectivity on bounded weighted degree follows if *each nonempty
subset* contains one point separated by at least one of the projections.
Individual projections may have many collisions.
-/
noncomputable section
namespace Turns.Reversal.Packed
open MvPolynomial Poles

abbrev Cyclic (m : ℕ) := AddMonoidAlgebra (ZMod 3) (ZMod m)
abbrev Weights := Fin 8 → ℕ

def variableAt (m : ℕ) (w : Weights) (j : Fin 8) : Cyclic m :=
  AddMonoidAlgebra.single (w j : ZMod m) 1

def project (m : ℕ) (w : Weights) : Poles.Poly →+* Cyclic m :=
  eval₂Hom AddMonoidAlgebra.singleZeroRingHom (variableAt m w)

def exponentAt (w : Weights) (d : Fin 8 →₀ ℕ) : ℕ := ∑ i, d i * w i

def indexAt (m : ℕ) (w : Weights) (a b r d e g h i _ : ℕ) : ℕ :=
  (a*w 0 + b*w 1 + r*w 2 + d*w 3 + e*w 4 + g*w 5 + h*w 6 + i*w 7) % m

def bucket (m : ℕ) (w : Weights) := Finite.decode (indexAt m w)

theorem bucket_eq (m : ℕ) (w : Weights) (x : ℕ) :
    bucket m w x = exponentAt w (exps x) % m := by
  simp [bucket, Finite.decode, indexAt, exponentAt, Fin.sum_univ_succ, digit,add_assoc]

theorem project_monomial (m : ℕ) (w : Weights) (d : Fin 8 →₀ ℕ) (a : ZMod 3) :
    project m w (monomial d a) = AddMonoidAlgebra.single (exponentAt w d : ZMod m) a := by
  rw [project, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have he (s : Finset (Fin 8)) : ∏ i ∈ s, variableAt m w i ^ d i =
      AddMonoidAlgebra.single ((∑ i ∈ s, d i * w i : ℕ) : ZMod m) (1 : ZMod 3) := by
    induction s using Finset.induction_on with
    | empty => simp [← AddMonoidAlgebra.one_def]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, variableAt,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      simp [nsmul_eq_mul]
  rw [he]
  change AddMonoidAlgebra.single 0 a * _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rfl

theorem project_coeff (m : ℕ) (w : Weights) (p : Poles.Poly) (u : ZMod m) :
    (project m w p).coeff u =
      ∑ d ∈ p.support, if (exponentAt w d : ZMod m) = u then p.coeff d else 0 := by
  conv => lhs; rw [p.as_sum]
  rw [map_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [project_monomial,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

def Separating (xs : List ℕ) (m : ℕ) (w : ℕ → Weights) :=
  ∀ s : Finset ℕ, s ⊆ xs.toFinset → s.Nonempty →
    ∃ j : ℕ, j < 3 ∧ ∃ x ∈ s, ∀ y ∈ s, bucket m (w j) y = bucket m (w j) x → y = x

theorem projection_zero {m : ℕ} {w : ℕ → Weights} {p : Poles.Poly} {xs : List ℕ}
    (hc : p.support ⊆ xs.toFinset.image exps) (hs : Separating xs m w)
    (hz : ∀ j, j < 3 → project m (w j) p = 0) : p = 0 := by
  classical
  by_contra hne
  have h₀ : p.support.Nonempty := (Finset.ne_empty_iff_nonempty.mp <| by simpa using hne)
  let s := xs.toFinset.filter (fun x => exps x ∈ p.support)
  have lift (d : Fin 8 →₀ ℕ) (hd : d ∈ p.support) : ∃ x ∈ s, exps x = d := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hc hd)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,hd⟩, rfl⟩
  obtain ⟨d,hd⟩ := h₀
  obtain ⟨v,hv,_⟩ := lift d hd
  obtain ⟨j,hj,x,hx,hi⟩ := hs s (Finset.filter_subset _ _) ⟨v,hv⟩
  have hxp := (Finset.mem_filter.mp hx).2
  have he := project_coeff m (w j) p (exponentAt (w j) (exps x))
  rw [hz _ hj, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Finset.sum_eq_single_of_mem _ hxp, ite_eq_left rfl] at he
  · exact (mem_support_iff.mp hxp) he.symm
  · intro d hd hne
    obtain ⟨y,hy,rfl⟩ := lift d hd
    apply ite_eq_right
    intro he
    rw [ZMod.natCast_eq_natCast_iff] at he
    apply hne
    apply congrArg exps
    apply hi y hy
    rwa [bucket_eq,bucket_eq]

end Turns.Reversal.Packed
