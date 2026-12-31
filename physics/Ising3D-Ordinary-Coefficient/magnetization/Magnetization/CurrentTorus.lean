import Magnetization.Connections
import Magnetization.TorusGraph
import Magnetization.TorusFKG
import Magnetization.CopyLaw
import Magnetization.ShellPath
import Magnetization.LongSum

/-!
# Specializing the component expansion to the torus

For each weighted pair consisting of a distant endpoint and a connected
set, choose a shell-crossing path. Its empirical mean is the observable
for the two-copy test. Translation invariance then computes the variance.
-/

namespace Magnetization
open Ising3D SpinGraph Finset
noncomputable section

private theorem sum_enumerate {α : Type} {t : Finset α}
    (e : Fin t.card ≃ ↥t) (f : α → ℝ) :
    (∑ i, f (e i)) = ∑ a ∈ t, f a := by
  rw [Equiv.sum_comp e (fun x : ↥t => f x)]
  conv_rhs => rw [← sum_attach, attach_eq_univ]

/-- The shell construction works with either derivation of the component
identities. The inputs are the long part of the covariance and the
bound on its total weight on this torus. -/
theorem current_torus_of_decomposition {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    {N R : ℕ} (hR : 4 * R < 2 * (N+2))
    (hsplit : let E := torusEdges (2*(N+2))
              ∀ O : Finset (InfraSite (2*(N+2))), 0 ∉ O →
                (∑ j ∈ O, cov E K h univ 0 j) =
                  ∑ p ∈ longPairs E K h O 0, mass E K h univ p.2 0 p.1 * miss E K h univ p.2)
    (hweight : let E := torusEdges (2*(N+2))
               ∀ O : Finset (InfraSite (2*(N+2))),
                 h * (∑ p ∈ longPairs E K h O 0, mass E K h univ p.2 0 p.1) ≤ mean E K h univ 0) :
    ∃ a : CurrentData h (torusMag K N h) (deriv (torusMag K N) h) R,
      a.Γ = liftedCov K h N := by
  let L := 2 * (N+2)
  let E := torusEdges L
  let O := outsideSites N R
  let t := longPairs E K h O 0
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let j := fun a => (e a).val.1
  let T := fun a => (e a).val.2
  have hpath (a : Fin t.card) : ∃ x : ℕ → (Fin 3 → ℤ), ∀ l ∈ range (R+1),
      dist (x l) 0 = l ∧ infraEmbed L (x l) ∈ T a := by
    have ht : (j a, T a) ∈ longPairs E K h O 0 := (e a).property
    obtain ⟨hmem,hj,hw⟩ := mem_filter.mp ht
    have hfar := (mem_sdiff.mp (mem_product.mp hmem).1).2
    refine shell_path hR _ (j a) hj hfar ?_
    by_contra hn
    apply hw
    simp [mass, link, show clusters E (T a) {0} = ∅ from not_nonempty_iff_eq_empty.mp hn]
  choose x hx using hpath
  let W (b : InfraSite L × Finset (InfraSite L)) := mass E K h univ b.2 0 b.1
  let D (b : InfraSite L × Finset (InfraSite L)) := miss E K h univ b.2
  have ho : (0 : InfraSite L) ∉ O := by
    intro h0
    apply (mem_sdiff.mp h0).2
    exact mem_image.mpr ⟨0, cube_mem_norm.mpr (by simp), infraEmbed_zero _⟩
  refine ⟨{
    Γ := liftedCov K h N
    count := t.card
    w := fun a => W (e a)
    D := fun a => D (e a)
    V := fun a => (∑ l ∈ range (R+1), ∑ b ∈ range (R+1),
      liftedCov K h N (x a l - x a b)) / ((R:ℝ)+1)^2
    x := x
    gamma_nn := liftedCov_nonneg hK h N
    weight_nn := fun a => mass_nn E hK h univ (T a) 0 (j a)
    split := ?_
    mass := ?_
    copies := ?_
    shell := fun i l hl => (hx i l hl).1
    variance := fun _ => rfl
  }, rfl⟩
  · rw [torusSusceptibility_split K h N R (by omega)]
    congr 1
    have hs := hsplit O ho
    simp_rw [torus_cov_origin] at hs
    exact hs.trans (sum_enumerate e (fun b => W b * D b)).symm
  · rw [sum_enumerate e W]
    exact (hweight O).trans_eq (torus_mean K h N 0)
  · intro a
    have ht := copy_law (torusEdges (2*(N+2))) hK hh univ (T a) (subset_univ _)
      (torusMag K N h) (fun i _ => torus_mean K h N i) R
      (fun l => infraEmbed (2*(N+2)) (x a l)) (fun l hl => (hx a l hl).2)
    simp_rw [torus_cov_lifted] at ht
    exact Classical.choice ht

/-- All the data needed for the short–long decomposition come from the
same torus Gibbs distribution. -/
theorem current_torus {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    {N R : ℕ} (hR : 4 * R < 2 * (N+2)) :
    ∃ a : CurrentData h (torusMag K N h) (deriv (torusMag K N) h) R,
      a.Γ = liftedCov K h N := by
  exact current_torus_of_decomposition hK hh hR
    (fun O => long_cov _ K h O 0) (fun O => long_mass _ hK hh O 0)

end
end Magnetization
