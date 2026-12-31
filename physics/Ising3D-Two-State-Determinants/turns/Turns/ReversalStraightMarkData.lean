import Turns.ReversalStraightMarkVariables

/-! # Exact finite straight chart at arbitrary nilpotent order -/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open Finset Tensor

/-- Active data are the values of 1−V, its inverse, and V⁻¹. The phase
and scalar identities are only needed on evaluation. -/
structure Data (K : Type*) where
  x : K
  t : K
  half : K
  active : Fin 3 → Bool
  v : Fin 3 → K
  u : Fin 3 → K
  z : Fin 3 → K

namespace Data
variable {K : Type*} [CommRing K] (d : Data K) (n : ℕ)
  (m : Finset (Fin 3)) (i j : Fin 3)

def state : State (Rep K) :=
  let ρ := param 5
  let E := ρ*param 1
  let A := param 0 - 8*E
  let B := param 3
  let q := param 4
  let F := param 2-2*B+4*E
  ⟨ρ,ρ^2*C d.t,ρ*A*C d.half,E,q,B,ρ*F-2*q,ρ*C d.t,
    C d.x,A*C d.x,param 1*C d.x,F*C d.x⟩

def W (i : Fin 3) : Rep K := 1+C d.x-axis i 1

def restStep (i : Fin 3) : Rep K := d.state.T*d.W i-d.state.a

def actStep (i : Fin 3) : Rep K :=
  (d.state.T+d.state.ρ-d.state.a)*C (d.u i)

def site (n : ℕ) (i : Fin 3) : Site (Rep K) :=
  ⟨d.active i,
    if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i,
    d.W i,
    if d.active i then C (d.z i) else geo n (d.restStep i),
    C (d.u i)⟩

def normal (n : ℕ) (i : Fin 3) : Rep K :=
  if d.active i then geo n (d.actStep i) else axis i (-1)

def excessK (n : ℕ) (i : Fin 3) : Rep K :=
  (tau^2-2*(1+C d.x)*axis i 1+(axis i 1)^2)*C d.t*(d.site n i).z

def hTerm (n : ℕ) (i : Fin 3) : Rep K :=
  (if d.active i then H d.state (d.site n i)
  else axis i 1+param 0*C d.x+
    d.state.ρ*(d.state.p+2*d.state.ρ*d.state.E)*d.excessK n i)*d.normal n i

def uTerm (n : ℕ) (i : Fin 3) : Rep K :=
  (if d.active i then U d.state (d.site n i)
  else d.state.B*(tau-axis i 1)+param 2*C d.x+
    d.state.ρ*(d.state.q-d.state.ρ*d.state.E)*d.excessK n i)*d.normal n i

def pairTerm (n : ℕ) (i j : Fin 3) : Rep K :=
  cross d.state (d.site n i) (d.site n j) * d.normal n i * d.normal n j

def determinant (n : ℕ) : Rep K :=
  tri (d.hTerm n 0) (d.hTerm n 1) (d.hTerm n 2)
    (d.uTerm n 0) (d.uTerm n 1) (d.uTerm n 2)
    (d.pairTerm n 0 1) (d.pairTerm n 1 2) (d.pairTerm n 2 0)

theorem rho_good : Good m 0 d.state.ρ := Good.rho

theorem a_good : Good m 0 d.state.a :=
  ((Good.rho (m:=m)).pow 2).prod (Good.C d.t)

theorem E_good : Good m 2 d.state.E :=
  Good.e.right Good.rho

theorem p_good : Good m 2 d.state.p :=
  ((Good.D.sub ((d.E_good m).right Good.eight)).right Good.rho).left (Good.C d.half)

theorem T_good : Good m 0 d.state.T := Good.rho.prod (Good.C d.t)
theorem e_good : Good m 2 d.state.e := Good.e.left (Good.C d.x)

theorem ell_bound : Bound m 1 d.state.ℓ := by
  have hb := Bound.B.right (Good.two (K:=K) (m:=m))
  have he := ((d.E_good m).right Good.four).bound.weaken (by decide : (1:ℤ) ≤ 2)
  exact (((Bound.V.weaken (by decide : (1:ℤ) ≤ 2)).sub hb).add he).right Good.rho
    |>.sub (Bound.q.right Good.two)

theorem W_good : Good m 0 (d.W i) :=
  (Good.one.add (Good.C d.x)).sub (Good.L_zero i)

theorem rest_good : Good m 0 (d.restStep i) :=
  ((d.T_good m).prod (d.W_good m i)).sub (d.a_good m)

theorem act_good : Good m 0 (d.actStep i) :=
  (((d.T_good m).add Good.rho).sub (d.a_good m)).prod (Good.C (d.u i))

theorem z_good : Good m 0 (d.site n i).z := by
  change Good m 0 (if d.active i then C (d.z i) else geo n (d.restStep i))
  split
  · exact Good.C _
  · exact (d.rest_good m i).geo n

theorem w_good : Good m 0 (d.site n i).w := by
  change Good m 0 (if d.active i then C (d.v i)+d.state.a else d.state.T*d.W i)
  split
  · exact (Good.C _).add (d.a_good m)
  · exact (d.T_good m).prod (d.W_good m i)

theorem ph_good : Good m 0 (phase (d.site n i)) :=
  (((d.w_good n m i).sub Good.two).pow 2).prod (d.z_good n m i)

theorem K_bound : Bound m (price m i) (d.excessK n i) := by
  have hp := price_bounds m i
  have hτ : Bound m (price m i) (tau^2 : Rep K) := by
    rw [sq]
    exact Bound.tau.mul Bound.tau (by omega)
  have h₁ := (Good.L_pos (m:=m) (K:=K) i).right
    (Good.two.prod (Good.one.add (Good.C d.x)))
  have h₂ : Bound m (price m i) ((axis i 1)^2 : Rep K) := by
    rw [sq]
    exact ((Good.L_pos i).left (Good.L_zero i)).bound
  exact (((hτ.sub h₁.bound).add h₂).left (Good.C d.t)).left (d.z_good n m i)

theorem pE_good : Good m 2 (d.state.p+2*d.state.ρ*d.state.E) :=
  (d.p_good m).add ((d.E_good m).right (Good.two.prod Good.rho))

theorem qE_bound : Bound m 1 (d.state.q-d.state.ρ*d.state.E) :=
  Bound.q.sub (((d.E_good m).right Good.rho).bound.weaken (by decide))

theorem h_good : Good m 0 (d.hTerm n i) := by
  rw [hTerm,normal]
  by_cases ha : d.active i = true
  · rw [ite_eq_left ha,ite_eq_left ha,H,ite_eq_left (show (d.site n i).active = true from ha)]
    have hp := ((d.pE_good m).left (d.ph_good n m i)).weaken (by decide : (0:ℤ) ≤ 2)
    have hd := ((d.p_good m).right Good.two).weaken (by decide : (0:ℤ) ≤ 2)
    exact (((((d.T_good m).neg.add (d.w_good n m i)).sub (d.rho_good m)).sub hp).add hd)
      |>.prod (Good.C (d.u i)) |>.prod ((d.act_good m i).geo n)
  · rw [ite_eq_right ha,ite_eq_right ha]
    have hx := (Good.D.left (Good.C (m:=m) d.x)).weaken (price_bounds m i).2
    have he := (((d.pE_good m).right Good.rho).bound.plus (d.K_bound n m i)).good
      (by omega : price m i < 2+price m i)
    exact (((Good.L_pos i).add hx).add he).mul (Good.L_inv i) (by omega)

/-- The marked denominator absorbs two units. An unmarked U still costs
one. This is also true when there are no inactive axes. -/
theorem u_bound :
    Bound m (if i ∈ m then 0 else 1) (d.uTerm n i) := by
  rw [uTerm,normal]
  by_cases ha : d.active i = true
  · rw [ite_eq_left ha,ite_eq_left ha,U,ite_eq_left (show (d.site n i).active = true from ha)]
    have hq := (d.qE_bound m).left (d.ph_good n m i)
    have hb := Bound.B.left (d.w_good n m i)
    have hu := (((hb.add (d.ell_bound m)).add hq).sub (Bound.q.right Good.two)).neg
    exact ((hu.left (Good.C (d.u i))).left ((d.act_good m i).geo n)).weaken
      (by split <;> decide)
  · rw [ite_eq_right ha,ite_eq_right ha]
    let c : ℤ := if i ∈ m then 1 else 0
    have hc : c ≤ price m i := by unfold c price; split <;> decide
    have h₁ : c ≤ 1 := by unfold c; split <;> decide
    have hb := Bound.B.plus ((Bound.tau.weaken h₁).sub ((Good.L_pos (K:=K) (m:=m) i).bound.weaken hc))
    have hv := (Bound.V.left (Good.C (m:=m) d.x)).weaken (by omega : 1+c ≤ 2)
    have he := ((d.qE_bound m).right Good.rho).plus ((d.K_bound n m i).weaken hc)
    apply ((hb.add hv).add he).mul (Good.L_inv i).bound
    unfold price c
    split <;> decide

theorem u_regular : Bound m 0 (d.uTerm n i) :=
  (d.u_bound n m i).weaken (by split <;> decide)

theorem u_strict (hi : i ∉ m) : Bound m 1 (d.uTerm n i) := by
  simpa only [ite_eq_right hi] using d.u_bound n m i

theorem cross_regular :
    Good m 2 (cross d.state (d.site n i) (d.site n j)) := by
  have hw := ((d.w_good n m i).sub (d.w_good n m j)).pow 2
  have hW := ((d.W_good m i).sub (d.W_good m j)).pow 2
  have hf := (((Good.one.sub (d.a_good m)).pow 2).prod (d.z_good n m i)).prod (d.z_good n m j)
  have he := (d.e_good m).left hw
  have hE := (d.E_good m).left hw
  rw [cross]
  apply Good.right _ hf
  split_ifs
  · exact ((hE.left (Good.C (d.u i))).left (Good.C (d.u j))).neg
  · exact he.left (Good.C (d.u i))
  · exact he.left (Good.C (d.u j))
  · exact ((d.E_good m).left hW).neg

theorem cross_both (ha : d.active i = false) (hb : d.active j = false)
    (hi : i ∈ m) (hj : j ∈ m) :
    Good m 6 (cross d.state (d.site n i) (d.site n j)) := by
  have hd : (d.site n i).W-(d.site n j).W = axis j 1-axis i 1 := by
    change d.W i - d.W j = _
    unfold W
    ring
  have hl : Good m 2 (axis j 1 - axis i 1 : Rep K) := by
    have hx := Good.L_pos (m:=m) (K:=K) j
    have hy := Good.L_pos (m:=m) (K:=K) i
    simp only [price,ite_eq_left hi,ite_eq_left hj] at hx hy
    exact hx.sub hy
  have hf := (((Good.one.sub (d.a_good m)).pow 2).prod (d.z_good n m i)).prod (d.z_good n m j)
  rw [cross,ite_eq_right (by exact Bool.eq_false_iff.mp ha : ¬(d.site n i).active = true),
    ite_eq_right (by exact Bool.eq_false_iff.mp hb : ¬(d.site n j).active = true),hd,
    sq (axis j 1-axis i 1)]
  exact ((d.E_good m).plus (hl.plus hl)).neg.right hf

def paid (m : Finset (Fin 3)) (i : Fin 3) : ℤ :=
  if d.active i then 0 else price m i

theorem normal_good : Good m (-(d.paid m i)) (d.normal n i) := by
  unfold paid normal
  split
  · simpa using (d.act_good m i).geo n
  · exact Good.L_inv i

theorem pair_good : Good m 0 (d.pairTerm n i j) := by
  have hi := d.normal_good n m i
  have hj := d.normal_good n m j
  by_cases h : d.paid m i+d.paid m j ≤ 2
  · exact ((d.cross_regular n m i j).plus hi).mul hj (by omega)
  have hp : d.active i = false ∧ d.active j = false ∧ i ∈ m ∧ j ∈ m := by
    unfold paid price at h
    split_ifs at h <;> simp_all
  obtain ⟨ha,hb,hm,hm'⟩ := hp
  apply ((d.cross_both n m i j ha hb hm hm').plus hi).mul hj
  simp [paid,ha,hb,price,hm,hm']

theorem pair_strict (hi : i ∉ m) (hj : j ∉ m) :
    Bound m 1 (d.pairTerm n i j) := by
  apply ((d.cross_regular n m i j).plus (d.normal_good n m i)).bound.mul
    (d.normal_good n m j).bound
  simp [paid,price,hi,hj]

theorem other {m : Finset (Fin 3)} {i j : Fin 3}
    (hm : m.card = 1) (hne : i ≠ j) (hi : i ∈ m) : j ∉ m := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hm
  rw [mem_singleton] at hi
  simpa [← hi] using Ne.symm hne

theorem uu_good (hne : i ≠ j) :
    Good m 0 (d.uTerm n i * d.uTerm n j) := by
  apply ((d.u_regular n m i).mul (d.u_regular n m j) le_rfl).strict
  intro hm
  by_cases hi : i ∈ m
  · exact (d.u_regular n m i).mul (d.u_strict n m j (other hm hne hi)) le_rfl
  · exact (d.u_strict n m i hi).mul (d.u_regular n m j) le_rfl

theorem pair_full (k : Fin 3) (hi : k ≠ i) (hj : k ≠ j) :
    Good m 0 (d.pairTerm n i j * (d.hTerm n k + d.uTerm n k)) := by
  have hp := d.pair_good n m i j
  rw [mul_add]
  apply (hp.prod (d.h_good n m k)).add
  apply (hp.bound.mul (d.u_regular n m k) le_rfl).strict
  intro hm
  by_cases hk : k ∈ m
  · exact (d.pair_strict n m i j (other hm hi hk) (other hm hj hk)).mul
      (d.u_regular n m k) le_rfl
  · exact hp.bound.mul (d.u_strict n m k hk) le_rfl

theorem determinant_good : Good m 0 (d.determinant n) := by
  have h := d.h_good n m
  have h₁₂ := d.uu_good n m 1 2 (by decide)
  have h₂₀ := d.uu_good n m 2 0 (by decide)
  have h₀₁ := d.uu_good n m 0 1 (by decide)
  have h₃ : Good m 0 (2*d.uTerm n 0*d.uTerm n 1*d.uTerm n 2) := by
    rw [mul_assoc 2, mul_assoc]
    apply (Good.two.bound.mul (h₀₁.bound.mul (d.u_regular n m 2) le_rfl) le_rfl).strict
    intro hm
    by_cases hi : (0 : Fin 3) ∈ m
    · have hs := d.u_strict n m 2 (other hm (by decide : (0 : Fin 3) ≠ 2) hi)
      exact Good.two.bound.mul (h₀₁.bound.mul hs le_rfl) le_rfl
    · rw [mul_assoc (d.uTerm n 0)]
      exact Good.two.bound.mul ((d.u_strict n m 0 hi).mul h₁₂.bound le_rfl) le_rfl
  rw [determinant,tri,mul_assoc (d.hTerm n 0) (d.uTerm n 1),
    mul_assoc (d.hTerm n 1) (d.uTerm n 2),mul_assoc (d.hTerm n 2) (d.uTerm n 0)]
  exact ((((((h 0).prod (h 1)).prod (h 2)).sub ((h 0).prod h₁₂)).sub ((h 1).prod h₂₀)).sub
    ((h 2).prod h₀₁)).sub h₃ |>.add (d.pair_full n m 0 1 2 (by decide) (by decide))
    |>.add (d.pair_full n m 1 2 0 (by decide) (by decide))
    |>.add (d.pair_full n m 2 0 1 (by decide) (by decide))

end Data
end Turns.Reversal.Straight.Mark

