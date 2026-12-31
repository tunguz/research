import Turns.CommonUniform
import Turns.UnitParity

/-! # A single sharp even order for every gauge and multiplier -/
namespace Turns
open Walk

def CommonFit (N : ℕ) : Prop :=
  ∃ (μ : ℂ) (T : Blocks ℂ) (P : Ray → (Mat ℂ)ˣ),
    Cube.CommonAction (gauge P T) ∧ Through N μ T

theorem CommonFit.truncate {n m : ℕ} (h : CommonFit m) (hn : n ≤ m) :
    CommonFit n := by
  obtain ⟨μ,T,P,hP,ht⟩ := h
  exact ⟨μ,T,P,hP,fun k hk hkn => ht k hk (hkn.trans hn)⟩

theorem CommonFit.odd {k : ℕ} (h : CommonFit (2*k)) : CommonFit (2*k+1) := by
  obtain ⟨μ,T,P,hP,ht⟩ := h
  refine ⟨μ,T,P,hP,?_⟩
  intro n hn hn'
  rcases Nat.eq_or_lt_of_le hn' with rfl | hl
  · rw [Unit.moment_odd T _ (by omega), Pressure.coeff_odd]
    simp
  · exact ht n hn (by omega)

theorem CommonFit.bound {n : ℕ} (h : ¬ CommonFit n) : 14 ≤ n := by
  apply SpinCertSharp.lower_bound
  intro μ T hc ht
  have he : Walk.gauge 1 T = T := by funext u v; simp [Walk.gauge]
  exact h ⟨μ,T,1,by rwa [he],ht⟩

theorem CommonFinite.sharp (h : CommonFinite) :
    ∃ m : ℕ, 7 ≤ m ∧ ∀ n, CommonFit n ↔ n < 2*m := by
  classical
  have hn : ∃ n, ¬ CommonFit n := by
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun ⟨μ,T,P,hP,ht⟩ => hN μ T P hP ht⟩
  let N := Nat.find hn
  have hN : ¬ CommonFit N := Nat.find_spec hn
  have hmin : ∀ k < N, CommonFit k :=
    fun _ hlt => by_contra fun hneg => Nat.find_min hn hlt hneg
  have he : N = 2*(N/2) := by
    by_contra hne
    have ho := (hmin (2*(N/2)) (by omega)).odd
    exact hN (ho.truncate (by omega))
  have h14 := CommonFit.bound hN
  refine ⟨N/2,by omega,fun n => ?_⟩
  rw [← he]
  exact ⟨fun hf => lt_of_not_ge (fun hge => hN (hf.truncate hge)), hmin n⟩

theorem CommonFinite.discrepancy (h : CommonFinite) :
    ∃ N : ℕ, ∀ (μ : ℂ) (T : Blocks ℂ) (P : Ray → (Mat ℂ)ˣ),
      Cube.CommonAction (gauge P T) → ∃ k ≤ N,
      PowerSeries.coeff k (μ • ctLogDet T) ≠
        PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ ℂ) Pressure.series) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun μ T P hP => ?_⟩
  by_contra! he
  exact hN μ T P hP ((through_iff _ _ _).mpr he)

end Turns
