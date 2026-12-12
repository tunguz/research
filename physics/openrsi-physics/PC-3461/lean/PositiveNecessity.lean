import PositiveReduction
import PositiveProfiles
import PositiveSpin
import PositiveKerr

/- Combine the necessary equations, admissible parameter range, twist
and Kerr parameter map in one theorem with the original hypotheses. -/
open Set BiaxialHorizon
set_option autoImplicit false
noncomputable section
namespace PC3461.Positive
open PositiveReduction PositiveProfiles PositiveTwist

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

def Domain (Λ s t : ℝ) : Prop :=
  0 ≤ s ∧ s < 1 ∧ Λ*s ≤ t+Λ ∧ 0 < t+Λ

/-- The metric and angular data in the chosen real Killing basis.
The sign of k can be changed by a reflection of the second generator. -/
structure Profile (Λ m a c : ℝ) (d : OrbitData) : Prop where
  positive : |a| < m
  rotating : 0 < c + Λ*m
  bound : Λ*|a| ≤ c + Λ*m
  warp : EqOn d.gamma (fun x => m+a*x) I
  radial : ∀ x ∈ I, d.gamma x * d.determinant x = (1-x^2)*(c + 3*Λ*m + Λ*a*x)
  angular : ∀ x ∈ I, d.gamma x * d.g11 x = c*(d.gamma x)^2 + (c+2*Λ*m)*(m^2-a^2)
  rotation : ∃ k : ℝ, (∀ x ∈ J, twist d x = k) ∧
    k^2 = 8*m*(m^2-a^2)*(c+2*Λ*m)*((c+Λ*m)^2-Λ^2*a^2) ∧
    ∀ x ∈ J, HasDerivAt (fun y => d.g12 y/d.g11 y) (k/(d.gamma x*d.g11 x^2)) x

variable {Λ m a c s t : ℝ} {d : OrbitData}

theorem necessary (hl : 0 < Λ) (r : RegularSphericalData (-1) 1 d)
    (v : VacuumEquations Λ (-1) 1 d) :
    ∃ m a c : ℝ, Profile Λ m a c d ∧ Domain Λ (|a|/m) (c/m) ∧
      ∃ R M A B : ℝ, PositiveKerr.Match Λ (|a|/m) (c/m) R M A B := by
  obtain ⟨m,a,hg⟩ := positive_affine hl r v
  obtain ⟨c,hq,hp⟩ := base r v
  obtain ⟨hm,hn,he,q,p⟩ := profile hl r hg hq hp
  have hnrm := normalized hm hn he
  obtain ⟨hs,hs1,ht,hns⟩ := hnrm
  obtain ⟨k,hk⟩ := twist_conserved r (entryP r v) (entryY r v)
  have hsq := PositiveSpin.value r hg q p hk (fun _ hx => energy r v hx)
  refine ⟨m,a,c,⟨hm,hn,he,hg,q,p,k,hk,hsq,?_⟩,⟨hs,hs1,ht,hns⟩,
    PositiveKerr.parameters _ _ _ hl hs hs1 ht hns⟩
  intro x hx
  rw [← hk x hx]
  exact omega_deriv r hx

/-- Identifying the two profile coordinates needs only the two endpoint
warp values and one interior value of Q. -/
theorem identify (hl : 0 < Λ) (r : RegularSphericalData (-1) 1 d)
    (v : VacuumEquations Λ (-1) 1 d)
    (hg : EqOn d.gamma (fun x => m+a*x) I)
    (hq : d.gamma 0*d.determinant 0 = c+3*Λ*m) : Profile Λ m a c d := by
  obtain ⟨m',a',c',h,_,_⟩ := necessary hl r v
  have h0 : (0 : ℝ) ∈ I := by norm_num
  have h1 : (1 : ℝ) ∈ I := by norm_num
  have em : m' = m := by simpa using (h.warp h0).symm.trans (hg h0)
  subst m'
  have ea : a' = a := by simpa using (h.warp h1).symm.trans (hg h1)
  subst a'
  have ec : c' = c := by simpa using (h.radial 0 h0).symm.trans hq
  subst c'
  exact h

#print axioms necessary
#print axioms identify
end PC3461.Positive
end
