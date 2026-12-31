import Turns.ReversalProjectionInfinity

/-!
# Linear functionals on integral proper fractions

This constructs the infinity test over a coefficient field and proves
compatibility with the integral test, including for arbitrary powers of
the denominator blocks. Values of the linear extension away from the
localization will never enter the result.
-/

noncomputable section
namespace Turns.Decay.PoleGroup
open scoped PowerSeries Polynomial
open Polynomial Turns.Projection

variable {K : Type*} [Field K] (G : PoleGroup K)
variable {f : K⟦X⟧}

theorem ambient_smul (c : K) (h : f ∈ G.split.ambient) :
    c • f ∈ G.split.ambient := by
  rw [PowerSeries.smul_eq_C_mul]
  apply G.split.ambient.mul_mem _ h
  rw [← coe_C]
  exact G.split.rmem (G.right_iff.mpr ⟨1,G.away.one_mem,Regular.polynomial _⟩)

theorem test_smul (c : K) (h : f ∈ G.split.ambient) :
    G.test (c • f) = c • G.test f := by
  by_cases hc : c = 0
  · rw [hc,zero_smul,zero_smul, G.test_right (G.split.right.zero_mem)]
  obtain ⟨A,hA,p,hp,hd,he⟩ := G.test_spec h
  obtain ⟨B,hB,q,hq⟩ := G.right_iff.mp (G.split.part_mem h).2
  have hleft : c • G.split.part f ∈ G.split.left := by
    refine G.left_iff.mpr ⟨A,hA,C c*p,?_,?_⟩
    · rw [PowerSeries.smul_eq_C_mul, mul_assoc, hp, coe_mul, coe_C]
    · rwa [degree_C_mul hc]
  have hright : c • f - c • G.split.part f ∈ G.split.right := by
    refine G.right_iff.mpr ⟨B,hB,C c*q,?_⟩
    rw [← smul_sub, PowerSeries.smul_eq_C_mul, mul_assoc, hq, coe_mul, coe_C]
  apply G.test_unique (G.ambient_smul c h)
  rw [Test, G.part_of_split hleft hright]
  refine ⟨A,hA,C c*p,?_,?_,?_⟩
  · rw [PowerSeries.smul_eq_C_mul, mul_assoc, hp, coe_mul, coe_C]
  · rwa [degree_C_mul hc]
  · rw [PowerSeries.smul_eq_C_mul, mul_assoc, he, reflect_C_mul, coe_mul, coe_C]

def space : Submodule K K⟦X⟧ where
  carrier := G.split.ambient
  zero_mem' := G.split.ambient.zero_mem
  add_mem' := G.split.ambient.add_mem
  smul_mem' c _ h := G.ambient_smul c h

def testLinear : G.space →ₗ[K] K⟦X⟧ where
  toFun f := G.test f
  map_add' f g := G.test_add f.2 g.2
  map_smul' c f := G.test_smul c f.2

theorem extension : ∃ π : K⟦X⟧ →ₗ[K] K⟦X⟧,
    ∀ f ∈ G.split.ambient, π f = G.test f := by
  obtain ⟨π,h⟩ := G.testLinear.exists_extend
  refine ⟨π,fun f hf => ?_⟩
  exact LinearMap.congr_fun h (⟨f,hf⟩ : G.space)

variable {R : Type*} [CommRing R] [Nontrivial R] (H : PoleGroup R) (ι : R →+* K)

def image : PoleGroup K where
  pole := H.pole.map (mapRingHom ι)
  away := H.away.map (mapRingHom ι)
  lead := by
    intro A hA
    obtain ⟨P,hP,rfl⟩ := Submonoid.mem_map.mp hA
    change IsUnit (P.map ι).leadingCoeff
    rw [leadingCoeff_map_eq_of_isUnit_leadingCoeff ι (H.lead P hP)]
    exact (H.lead P hP).map ι
  base := by
    intro A hA
    obtain ⟨P,hP,rfl⟩ := Submonoid.mem_map.mp hA
    change IsUnit ((P.map ι).coeff 0)
    rw [coeff_map]
    exact (H.base P hP).map ι
  coprime := by
    intro A hA B hB
    obtain ⟨P,hP,rfl⟩ := Submonoid.mem_map.mp hA
    obtain ⟨Q,hQ,rfl⟩ := Submonoid.mem_map.mp hB
    exact (H.coprime P hP Q hQ).map (mapRingHom ι)

variable {z : R⟦X⟧}

theorem image_mem (h : z ∈ H.split.ambient) :
    PowerSeries.map ι z ∈ (H.image ι).split.ambient := by
  obtain ⟨P,hP,Q,hQ,hf⟩ := H.ambient_iff.mp h
  refine (H.image ι).ambient_iff.mpr ⟨P.map ι,Submonoid.mem_map_of_mem (mapRingHom ι) hP,
    Q.map ι,Submonoid.mem_map_of_mem (mapRingHom ι) hQ,?_⟩
  rw [← Polynomial.map_mul]
  exact hf.map ι

theorem image_test (h : z ∈ H.split.ambient) :
    (H.image ι).test (PowerSeries.map ι z) = PowerSeries.map ι (H.test z) := by
  obtain ⟨hl,hr⟩ := H.split.part_mem h
  obtain ⟨P,hP,hp⟩ := H.left_iff.mp hl
  obtain ⟨Q,hQ,hq⟩ := H.right_iff.mp hr
  have hL := (H.image ι).left_iff.mpr ⟨P.map ι,Submonoid.mem_map_of_mem (mapRingHom ι) hP,
    hp.map (H.lead P hP) ι⟩
  have hR := (H.image ι).right_iff.mpr ⟨Q.map ι, Submonoid.mem_map_of_mem (mapRingHom ι) hQ,hq.map ι⟩
  rw [map_sub] at hR
  apply (H.image ι).test_unique (H.image_mem ι h)
  obtain ⟨A,hA,ha⟩ := H.test_spec h
  rw [Test, (H.image ι).part_of_split hL hR]
  exact ⟨A.map ι,Submonoid.mem_map_of_mem (mapRingHom ι) hA,ha.map (H.lead A hA) ι⟩

theorem integral_extension :
    ∃ π : K⟦X⟧ →ₗ[K] K⟦X⟧, ∀ f ∈ H.split.ambient,
      π (PowerSeries.map ι f) = PowerSeries.map ι (H.test f) := by
  obtain ⟨π,hπ⟩ := (H.image ι).extension
  exact ⟨π,fun f hf => (hπ _ (H.image_mem ι hf)).trans (H.image_test ι hf)⟩

end Turns.Decay.PoleGroup
