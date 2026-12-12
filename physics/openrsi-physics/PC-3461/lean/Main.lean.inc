open Reduction

section
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

/-- Reconstruction using only scalar differential equations and explicit
scalar inequalities. The independent axes and the vacuum equations are
conclusions, not assumptions. -/
theorem reconstruct {G A B Q R W : ℝ → ℝ} (j : Jet G A B Q R W)
    (right : Q 1 = 0) (leftSlope : 0 < derivWithin Q I (-1))
    (rightSlope : derivWithin Q I 1 < 0)
    (g : ∀ x ∈ I, 0.21 < G x ∧ G x < 0.22)
    (a : ∀ x ∈ I, |A x| < 0.000017) (b : ∀ x ∈ I, |B x| < 0.000034)
    (r : ∀ x ∈ I, |R x| < 0.72)
    (p : ∀ x ∈ I, 0.32 < Jet.P G A B Q R x ∧ Jet.P G A B Q R x < 0.35) :
    ∃ d : OrbitData, d.gamma = G ∧ RegularSphericalData (-1) 1 d ∧
      VacuumEquations (-1) (-1) 1 d := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ha : (-1 : ℝ) ∈ I := by norm_num
  let P := Jet.P G A B Q R
  let S := Jet.S G A B Q R W
  let k := Real.sqrt (Jet.K G A B Q R W (-1))
  have pp : ∀ x ∈ I, 0 < P x := fun x hx => lt_trans (by norm_num) (p x hx).1
  have pk : 0 < Jet.K G A B Q R W (-1) := by
    have hl := kBound (g _ ha) (a _ ha) (b _ ha) (r _ ha) (p _ ha)
    simp only [Jet.K, kVal, Jet.S, sVal, j.left, zero_mul, add_zero]
    exact lt_trans (by norm_num) hl
  have hk : 0 < k := Real.sqrt_pos.mpr pk
  have ek (x : ℝ) (hx : x ∈ J) :
      k^2 = kVal (G x) (A x) (B x) (Q x) (R x) (P x) (S x) :=
    (Real.sq_sqrt pk.le).trans (j.conserved hx)
  obtain ⟨om, hom, hrot⟩ := twist_exists (k := k) hab j.cg j.smoothP j.pg pp
  have axes := axisData_of_profile hab j.cg j.smoothP j.cq hom j.pg pp j.pq
    j.left right leftSlope rightSlope hk hrot
  have flow := toFlow j (P := P) (S := S) (fun _ => rfl) (fun _ => rfl)
    j.smoothP.continuousOn j.smoothS.continuousOn pp ek hrot
  exact ⟨_, rfl, horizonData_regular axes, vacuum_of_flow flow⟩

theorem profile_witness {G Q w : ℝ → ℝ}
    (e : Enclosure G Q w) (h : RestoreInput G Q w) :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧ VacuumEquations (-1) (-1) 1 d ∧
      iteratedDeriv 3 d.gamma 0 = d.gamma 0 / 10000 := by
  obtain ⟨_, qb, sl, sr⟩ := e.endpoints
  obtain ⟨d, eq, reg, vac⟩ := reconstruct (e.jet h) qb sl sr e.g e.a e.b e.rBound e.pBound
  exact ⟨d, reg, vac, by rw [eq]; exact (restore G Q w h).2⟩

theorem conflict_of_profile {G Q w : ℝ → ℝ}
    (e : Enclosure G Q w) (h : RestoreInput G Q w) : ¬ AffineTarget := by
  obtain ⟨_, reg, vac, center⟩ := profile_witness e h
  exact contradicts_target reg vac center

#print axioms reconstruct
#print axioms profile_witness
#print axioms conflict_of_profile
end
