import KerrSmooth

/- In a polar chart, Wᵢ is the ith squared direction cosine times
the angle velocity. Nᵢ is the squared Cartesian speed of that complex
coordinate. Both combinations are regular at a collapsing azimuth. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Kerr
open Global Horizon

def first (x : ℝ) (u : Plane) : Plane := ![z x*u 0,y x*u 1]
def second (x dx : ℝ) (u : Plane) : Plane :=
  ![dx^2/(16*z x)+z x*u 0^2,dx^2/(16*y x)+y x*u 1^2]
def moved (x : ℝ) (W h : Plane) : Plane := W+first x h
def boosted (x : ℝ) (W N h : Plane) : Plane :=
  ![N 0+2*W 0*h 0+z x*h 0^2,N 1+2*W 1*h 1+y x*h 1^2]

theorem first_add (x : ℝ) (u h : Plane) : moved x (first x u) h = first x (u+h) := by
  ext i
  fin_cases i <;> simp [moved,first,mul_add]
theorem second_add (x dx : ℝ) (u h : Plane) :
    boosted x (first x u) (second x dx u) h = second x dx (u+h) := by
  ext i
  fin_cases i <;> simp [boosted,first,second] <;> ring

variable (p : Horizon) {x t : ℝ}
def mixed (W : Plane) := p.a/p.C*W 0+p.b/p.D*W 1
def block (x t dx : ℝ) (N : Plane) :=
  p.A₀ t/p.C*N 0+p.B₀ t/p.D*N 1+
    p.l*(p.A₀ t/p.C-p.B₀ t/p.D)^2/(16*p.W x*p.f₀ t)*dx^2

theorem mixed_eq (x : ℝ) (u : Plane) : mixed p (first x u) = p.one x u := by
  simp [mixed,first,one]
  ring

theorem block_eq (hx : x ∈ J) (ht : 0 < t) (dx : ℝ) (u : Plane) :
    block p x t dx (second x dx u) =
      p.U₀ x t/p.Δ x/(4*(1-x^2))*dx^2+p.diag x t u u := by
  have hw : 0 < p.W x := by
    rw [p.Weq]
    exact div_pos (p.pΔ (Ioo_subset_Icc_self hx)) (mul_pos p.pC p.pD)
  have h : 1-x^2 = 4*z x*y x := by unfold z y; ring
  have hy : 0 < y x := by unfold y; linarith [hx.1]
  have hz : 0 < z x := by unfold z; linarith [hx.2]
  rw [← p.polar_eq (Ioo_subset_Icc_self hx) ht,h]
  simp only [block,second,Horizon.polar,diag,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [(p.pf₀ ht).ne',p.pC.ne',p.pD.ne']
  ring

def correction (ρ V ε : ℝ) := (p.linTerm ρ ε*V) • p.gradient (p.square ρ ε)

def regular (x ρ V dr dx : ℝ) (W N : Plane) (ε : ℝ) :=
  let t := p.square ρ ε
  let h := correction p ρ V ε
  let j := mixed p (moved x W h)
  p.F x t*(ε*dr)^2+block p x t dx (boosted x W N h)+
    p.mass/p.U₀ x t*(p.F x t*(ε*dr)-j)^2+
    2*(p.mass/p.U₀ x t)*p.χ x t*p.F x t*V*dr-
    (p.linTerm ρ ε)^2*(p.E₀ t/(p.A₀ t*p.B₀ t))*(p.χ x t*V^2-2*V*ε*j)

theorem regular_eq (hx : x ∈ J) (ρ V dr dx ε : ℝ) (u : Plane) (ht : 0<p.square ρ ε) :
    regular p x ρ V dr dx (first x u) (second x dx u) ε = p.regularized x ρ V dr dx u ε := by
  unfold regular regularized
  dsimp only
  rw [first_add,second_add,block_eq p hx ht,mixed_eq,← add_assoc]
  rfl

#print axioms block_eq
#print axioms regular_eq
end PC3461.Kerr
end
