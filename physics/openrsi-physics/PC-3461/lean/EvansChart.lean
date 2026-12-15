import EvansFunction

/-! Components in the chart (τ, ψ, μ, φ, y). The tangential coordinates
use corotating time. The radial coordinate is y = r_BL² - 7/5. The symbol
r in the scalar algebra denotes y. The physical perturbation has entries
exp(λτ) times the contraction of orient with the ten field amplitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol

open Function2 in
def met (i j : Fin 5) : Function2 :=
  let X := 5*r + 7
  let Z := 125*r^2 + 350*r + 1176
  match min i.val j.val, max i.val j.val with
  | 0,0 => rat 25 19 * r^2 * ix
  | 0,1 => r * (5*r + 14) * ix
  | 0,3 => rat 1 2 * m * r * (5*r + 14) * ix
  | 1,1 => rat 1 25 * Z * ix
  | 1,3 => rat 1 50 * m * Z * ix
  | 2,2 => rat 1 20 * X * iv
  | 3,3 => rat 1 100 * (931*m^2 + 5*X^2) * ix
  | 4,4 => rat 1 4 * X * ir^2 * ia
  | _,_ => 0

open Scalar in
def metInv (i j : Fin 5) : Scalar :=
  let ir := inv {r := 1}
  let ix := inv {x := 1}
  let ia := inv {a := 1}
  let iv := inv {v := 1}
  match min i.val j.val, max i.val j.val with
  | 0,0 => rat (-19) 350 * (125*r^2 + 350*r + 1176) * ir^2 * ia
  | 0,1 => rat 19 14 * (5*r + 14) * ir * ia
  | 1,1 => rat 5 14 * ((95*r + 399)*m^2 - 25*r - 35) * iv * ix * ia
  | 1,3 => -(10*m) * iv * ix
  | 2,2 => 20 * (1-m^2) * ix
  | 3,3 => 20 * iv * ix
  | 4,4 => 4 * r^2 * (5*r + 26) * ix
  | _,_ => 0

open Function2 in
def orient (i j : Fin 5) (a : Fin 10) : Function2 :=
  let x := r + rat 7 5
  let Y := rat 1 2 * (3*m^2 - 1)
  let G := 3*m
  let v := 1 - m^2
  let J := rat 3 2
  let h := rat 1 2 * m
  let shift := 25*r*(5*r + 14)*iz
  let xs := x * shift
  match min i.val j.val, max i.val j.val, a.val with
  | 0,0,0 => 5*r^2*ix*Y
  | 0,0,1 => 2*r*shift*Y
  | 0,0,4 => xs*shift*Y
  | 0,1,1 => r*Y
  | 0,1,4 => xs*Y
  | 0,2,2 => r*G
  | 0,2,5 => xs*G
  | 0,3,1 => r*h*Y
  | 0,3,3 => r*G*v
  | 0,3,4 => xs*h*Y
  | 0,3,6 => xs*G*v
  | 1,1,4 => x*Y
  | 1,2,5 => x*G
  | 1,3,4 => x*h*Y
  | 1,3,6 => x*G*v
  | 2,2,7 => x*Y*iv
  | 2,2,8 => x*J
  | 2,3,5 => x*h*G
  | 2,3,9 => x*J*v
  | 3,3,4 => x*h^2*Y
  | 3,3,6 => x*m*G*v
  | 3,3,7 => x*v*Y
  | 3,3,8 => -(x*J*v^2)
  | _,_,_ => 0

theorem met_symm (i j : Fin 5) : met i j = met j i := by
  unfold met
  rw [min_comm i.val, max_comm i.val]

theorem metInv_symm (i j : Fin 5) : metInv i j = metInv j i := by
  unfold metInv
  rw [min_comm i.val, max_comm i.val]

theorem orient_symm (i j : Fin 5) (a : Fin 10) : orient i j a = orient j i a := by
  unfold orient
  rw [min_comm i.val, max_comm i.val]

#print axioms met_symm
#print axioms metInv_symm
#print axioms orient_symm
end PC3461.Evans.Symbol
