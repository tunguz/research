import OrbitRods

/- A faithful 3-dimensional real linear representation of a two-torus
cannot exist. Two independent involutions and their commuting square
roots suffice. This argument needs no classification of Lie subgroups. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus

abbrev T := ℝ × ℂ
abbrev Plane := ℝ × ℝ
abbrev Endo := T →L[ℝ] T

private theorem pair {A : Endo} {x : T} {a b : ℝ} (hn : x ≠ 0) (sq : A (A x) = -x)
    (h : a • x + b • A x = 0) : a=0 ∧ b=0 := by
  have k := congrArg A h
  rw [map_add,map_smul,map_smul,sq,map_zero] at k
  have e : (a^2+b^2) • x = 0 := by
    calc
      _ = a • (a • x+b • A x)-b • (a • A x+b • -x) := by module
      _ = 0 := by rw [h,k,smul_zero,smul_zero,sub_zero]
  have m := (smul_eq_zero.mp e).resolve_right hn
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b]),sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a])⟩

private theorem size {A B S : Endo} {x y : T} (nx : x ≠ 0) (ny : y ≠ 0)
    (ax : A (A x) = -x) (by' : B (B y) = -y)
    (sx : S x = x) (sa : S (A x) = A x) (sy : S y = -y) (sb : S (B y) = -B y) : False := by
  have h : LinearIndependent ℝ ![x,A x,y,B y] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp [Fin.sum_univ_succ] at hc
    have k := congrArg S hc
    simp only [map_add,map_smul,sx,sa,sy,sb,map_zero] at k
    have xs : c 0 • x+c 1 • A x = 0 := by
      calc
        _ = (2:ℝ)⁻¹ • ((c 0 • x+(c 1 • A x+(c 2 • y+c 3 • B y)))+
          (c 0 • x+(c 1 • A x+(c 2 • -y+c 3 • -B y)))) := by module
        _ = 0 := by rw [hc,k,add_zero,smul_zero]
    have ys : c 2 • y+c 3 • B y = 0 := by
      rw [← add_assoc,xs,zero_add] at hc
      exact hc
    obtain ⟨u,v⟩ := pair nx ax xs
    obtain ⟨w,z⟩ := pair ny by' ys
    fin_cases i <;> assumption
  have q := h.fintype_card_le_finrank
  simp [T,Module.finrank_prod,Complex.finrank_real_complex] at q

private def quarter : UnitAddCircle := (↑((1:ℝ)/4) : UnitAddCircle)
private theorem q2 : quarter + quarter ≠ 0 := by
  rw [quarter,← AddCircle.coe_add]
  intro h
  obtain ⟨n,e⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,mul_one] at e
  have l : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have r : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega
private theorem q4 : quarter+quarter+(quarter+quarter)=0 := by
  rw [quarter,← AddCircle.coe_add,← AddCircle.coe_add]
  norm_num

theorem no_fixed (R : Torus → Endo) (zero : ∀ x, R 0 x = x)
    (add : ∀ t u x, R (t+u) x = R t (R u x))
    (faithful : ∀ t, (∀ x, R t x = x) → t = 0) : False := by
  let a : Torus := (quarter,0)
  let b : Torus := (0,quarter)
  let m := a+a
  let n := b+b
  have m4 : m+m=0 := Prod.ext q4 (by simp [m,a])
  have n4 : n+n=0 := Prod.ext (by simp [n,b]) q4
  have m2 : m ≠ 0 := fun h => q2 (congrArg Prod.fst h)
  have n2 : n ≠ 0 := fun h => q2 (congrArg Prod.snd h)
  have commute (t u : Torus) (x : T) : R t (R u x) = R u (R t x) := by
    rw [← add,← add,add_comm t]
  have negative (t : Torus) (ht : t ≠ 0) (hh : t+t=0) :
      ∃ z, z ≠ 0 ∧ R t z = -z := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt (faithful t) ht)
    exact ⟨R t x-x,sub_ne_zero.mpr hx,by rw [map_sub,← add,hh,zero,neg_sub]⟩
  obtain ⟨x,nx,mx⟩ := negative m m2 m4
  have mn : m+n ≠ 0 := fun h => q2 (by simpa [m,n,a,b] using congrArg Prod.fst h)
  by_cases w : R n x = x
  · obtain ⟨y,ny,ey⟩ := negative n n2 n4
    exact size (A:=R a) (B:=R b) nx ny ((add a a _).symm.trans mx) ((add b b _).symm.trans ey)
      w (by rw [commute,w]) ey (by rw [commute,ey,map_neg])
  let z := R n x-x
  have nz : z ≠ 0 := sub_ne_zero.mpr w
  have mz : R m z = -z := by unfold z; rw [map_sub,commute,mx,map_neg,neg_sub]; abel
  have en : R n z = -z := by unfold z; rw [map_sub,← add,n4,zero,neg_sub]
  have ez : R (m+n) z = z := by rw [add,en,map_neg,mz,neg_neg]
  have q : m+n+(m+n)=0 := by rw [add_add_add_comm,m4,n4,add_zero]
  obtain ⟨y,ny,ey⟩ := negative (m+n) mn q
  have e : R (a+b) (R (a+b) y) = -y := by rw [← add,add_add_add_comm]; exact ey
  exact size (A:=R a) (B:=R (a+b)) nz ny ((add a a _).symm.trans mz) e
    ez (by rw [commute,ez]) ey (by rw [commute,ey,map_neg])

#print axioms no_fixed
end PC3461.Action
end
