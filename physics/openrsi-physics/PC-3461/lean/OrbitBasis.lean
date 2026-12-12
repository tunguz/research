import OrbitModel

/- The section may arrive in an arbitrary effective torus basis.
The lattice in its given angular Killing coordinates is exactly the
one read from the lens label, including the common 2π in shifts. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global AdSGeometry

abbrev Basis := (ℝ × ℝ) ≃ₗ[ℝ] Plane

def vector (P : Rod) : ℝ × ℝ := (P.1,P.2)

def mix (P Q : Rod) (z : ℝ × ℝ) := z.1 • vector P + z.2 • vector Q

def angularLattice (B : Basis) := LensLattice.periods.map B.toLinearMap.toAddMonoidHom

variable {P Q : Rod}

theorem mix_surj (hd : det P Q ≠ 0) : Function.Surjective (mix P Q) := by
  intro y
  have e : (det P Q:ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨((Q.2*y.1-Q.1*y.2)/(det P Q),(P.1*y.2-P.2*y.1)/(det P Q)),?_⟩
  ext <;> simp [mix,vector] <;> field_simp [e] <;> simp [det] <;> ring

theorem mix_reduce (P Q : Rod) (z : ℝ × ℝ) :
    LensLattice.reduce (mix P Q z) = turns P Q (LensLattice.reduce z) := by
  have aux (a : ℤ) (x : ℝ) : ((↑(x*a) : UnitAddCircle)) = a • (↑x : UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_comm]
  apply Prod.ext
  · change ↑(z.1*P.1+z.2*Q.1) = P.1 • (↑z.1 : UnitAddCircle)+Q.1 • (↑z.2 : UnitAddCircle)
    rw [AddCircle.coe_add,aux,aux]
  change ↑(z.1*P.2+z.2*Q.2) = P.2 • (↑z.1 : UnitAddCircle)+Q.2 • (↑z.2 : UnitAddCircle)
  rw [AddCircle.coe_add,aux,aux]

variable {Λ a b : ℝ} {d : OrbitData} (p : Norm.Frame Λ a b d)
  {n : ℕ} [NeZero n] {q : (ZMod n)ˣ} {B : Basis}

theorem mix_angle (hp : B (vector P) = p.rod 1) (hq : B (vector Q) = p.rod (-1))
    (z : ℝ × ℝ) :
    B (mix P Q z) = Lens.basis (p.rod 1) (p.rod (-1)) z := by
  rw [mix,map_add,map_smul,map_smul,hp,hq]
  rfl

theorem lattice_eq (hp : B (vector P) = p.rod 1) (hq : B (vector Q) = p.rod (-1))
    (hd : det P Q ≠ 0) (e : periods P Q = LensLattice.lattice q) :
    angularLattice B = p.periods q := by
  have m (z : ℝ × ℝ) : mix P Q z ∈ LensLattice.periods ↔ z ∈ LensLattice.lattice q := by
    rw [← e]
    exact (mix_reduce P Q z).congr_left
  ext w
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := mix_surj hd y
    exact ⟨z,(m z).mp hy,(mix_angle p hp hq z).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨mix P Q z,(m z).mpr hz,mix_angle p hp hq z⟩

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

theorem transfer {s : Slice P Q H} {F : H ≃ₜ Horizon q} (g : Glued s q F)
    (hp : B (vector P) = p.rod 1) (hq : B (vector Q) = p.rod (-1))
    (V R : ℝ) (x : Segment) (z : ℝ × ℝ) :
    spacetime p F (V,R,LensLattice.reduce z +ᵥ s.path x) =
      p.project q (shift (V,R,Norm.Frame.φ a b x.val,0,0) (B z)) := by
  obtain ⟨w,rfl⟩ := mix_surj s.independent z
  rw [mix_reduce,mix_angle p hp hq]
  exact glued p g V R x w

#print axioms mix_surj
#print axioms mix_reduce
#print axioms lattice_eq
#print axioms transfer
end PC3461.Orbit
end
