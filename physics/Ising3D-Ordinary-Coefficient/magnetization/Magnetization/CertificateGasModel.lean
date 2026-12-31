import Magnetization.CertificateGas
import Ising.PaperII.Results.Definitions.Model

/-!
# Identification of the site gas with the polynomial of Li, Li, Qi and Sun

On a finite graph of maximum degree at most six, setting the interaction
factor to `1 / Y` and each site activity to `z * Y ^ 3` reproduces
`IsingGalois.Qpoly`. The degree bound keeps all powers of `Y` nonnegative.
-/

namespace Magnetization.Certificate.Outer

noncomputable section

open Finset Polynomial

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V]

/-- Evaluate the two polynomial variables at the activity and temperature. -/
def Qeval (z Y : ℂ) : ℂ :=
  ((IsingGalois.Qpoly G).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) Y)).eval z

theorem edgeCount_eq_edgesIn (T : Finset V) :
    edgeCount G T = IsingGalois.edgesIn G T :=
  (G.card_filter_edgeFinset_toFinset_subset T).symm

omit [DecidableEq V] in
theorem edgeCount_le (T : Finset V) (hdeg : ∀ i : V, (nbr G univ i).card ≤ 6) :
    edgeCount G T ≤ 3 * T.card := by
  have h : 2 * edgeCount G T ≤ ∑ _i ∈ T, 6 := by
    rw [edgeCount_twice]
    refine Finset.sum_le_sum fun i _ ↦ le_trans (card_le_card ?_) (hdeg i)
    exact filter_subset_filter _ (subset_univ T)
  simp only [sum_const, smul_eq_mul] at h
  omega

theorem Z_eq_Qeval (z Y : ℂ) (hY : Y ≠ 0) (hdeg : ∀ i : V, (nbr G univ i).card ≤ 6) :
    Z G (1 / Y) univ (fun _ ↦ z * Y ^ 3) = Qeval G z Y := by
  rw [Z, powerset_univ, Qeval, IsingGalois.Qpoly, Polynomial.map_sum, eval_finsetSum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_const, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval_mul,
      eval_C, eval_pow, eval_X, coe_eval₂RingHom, eval₂_pow, eval₂_X,
      ← edgeCount_eq_edgesIn, pow_sub₀ _ hY (edgeCount_le G T hdeg), pow_mul, mul_pow,
      one_div, inv_pow]
  ring

/-- There are at most six distinct neighbours even on tori for which
the positive and negative displacements coincide. -/
theorem torus_nbr_le (L : ℕ) [NeZero L] (x : IsingGalois.Torus L) :
    (nbr (IsingGalois.torusGraph L) univ x).card ≤ 6 := by
  let step : Fin 3 × Bool → IsingGalois.Torus L := fun e j ↦
    if j = e.1 then if e.2 then x j + 1 else x j - 1 else x j
  have hsub : nbr (IsingGalois.torusGraph L) univ x ⊆ univ.image step := by
    intro y hy
    have hadj := (mem_filter.mp hy).2
    rw [IsingGalois.torusGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ⟨i, h, hi⟩ | ⟨i, h, hi⟩
    · refine mem_image.mpr ⟨(i, true), mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simpa [step] using hi.symm
      · simpa [step, hj] using h j hj
    · refine mem_image.mpr ⟨(i, false), mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simp [step, hi]
      · simpa [step, hj] using (h j hj).symm
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- Specialization to the periodic cubic lattice. -/
theorem Z_torus_eq (L : ℕ) [NeZero L] (z Y : ℂ) (hY : Y ≠ 0) :
    Z (IsingGalois.torusGraph L) (1 / Y) univ (fun _ ↦ z * Y ^ 3) =
      ((IsingGalois.QV L).map (eval₂RingHom (Int.castRingHom ℂ) Y)).eval z :=
  Z_eq_Qeval _ z Y hY (torus_nbr_le L)

end

end Magnetization.Certificate.Outer
