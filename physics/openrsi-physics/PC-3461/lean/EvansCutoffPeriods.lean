import EvansCutoffGauge

/-! The two unit circles in the gauge argument are the physical Hopf
phases (ψ ± φ/2) / (2π). Their joint period lattice allows the mixed
shift (π, 2π). No independent period of 2π for φ is imposed. -/
open Set
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

theorem hopf_angles (ψ φ : ℝ) :
    hopf ψ + azimuth φ = (↑((ψ+φ/2)/(2*Real.pi)),↑((ψ-φ/2)/(2*Real.pi))) := by
  apply Prod.ext
  · change (↑(ψ/(2*Real.pi)) : AddCircle (1:ℝ)) + ↑(φ/(4*Real.pi)) =
      ↑((ψ+φ/2)/(2*Real.pi))
    rw [← AddCircle.coe_add]
    congr 1
    field_simp
    ring
  · change (↑(ψ/(2*Real.pi)) : AddCircle (1:ℝ)) + ↑(-φ/(4*Real.pi)) =
      ↑((ψ-φ/2)/(2*Real.pi))
    rw [← AddCircle.coe_add]
    congr 1
    field_simp
    ring

theorem hopf_periods (ψ φ : ℝ) :
    hopf ψ + azimuth φ = 0 ↔
      ∃ n m : ℤ, ψ + φ/2 = n*(2*Real.pi) ∧ ψ - φ/2 = m*(2*Real.pi) := by
  rw [hopf_angles]
  change ((↑((ψ+φ/2)/(2*Real.pi)) : AddCircle (1:ℝ)),(↑((ψ-φ/2)/(2*Real.pi)) :
    AddCircle (1:ℝ))) = (0,0) ↔ _
  simp only [Prod.mk.injEq, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨n,hn⟩,⟨m,hm⟩⟩
    exact ⟨n,m,(div_eq_iff (by positivity)).mp hn.symm,(div_eq_iff (by positivity)).mp hm.symm⟩
  · rintro ⟨n,m,hn,hm⟩
    exact ⟨⟨n,((div_eq_iff (by positivity)).mpr hn).symm⟩,
      ⟨m,((div_eq_iff (by positivity)).mpr hm).symm⟩⟩

theorem hopf_surjective (a : Angles) : ∃ ψ φ, hopf ψ + azimuth φ = a := by
  obtain ⟨u,v⟩ := a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective v
  refine ⟨(x+y)*Real.pi, (x-y)*(2*Real.pi),?_⟩
  rw [hopf_angles]
  have h₁ : ((x+y)*Real.pi + (x-y)*(2*Real.pi)/2)/(2*Real.pi) = x := by field_simp; ring
  have h₂ : ((x+y)*Real.pi - (x-y)*(2*Real.pi)/2)/(2*Real.pi) = y := by field_simp; ring
  rw [h₁,h₂]

theorem Generator.generates_iff_angles {d : ℝ} (F : Generator d) (s : Rate) (H : MetricField) :
    F.generates s H ↔
    ∀ t ∈ Ioo (0:ℝ) d, ∀ ht : t ∈ Ioo (0:ℝ) 1, ∀ τ, ∀ μ (hm : μ ∈ Ioo (-1:ℝ) 1),
      ∀ ψ φ i j, let p := compactPoint s ht hm
        F.coordinateLie t τ μ (hopf ψ + azimuth φ) i j = toLog p.r (H τ p) i j := by
  constructor
  · exact fun h t hd ht τ μ hm ψ φ => h t hd ht τ μ hm (hopf ψ + azimuth φ)
  · intro h t hd ht τ μ hm a
    obtain ⟨ψ,φ,rfl⟩ := hopf_surjective a
    exact h t hd ht τ μ hm ψ φ

#print axioms hopf_periods
#print axioms hopf_surjective
#print axioms Generator.generates_iff_angles
end PC3461.Evans.Geometry
