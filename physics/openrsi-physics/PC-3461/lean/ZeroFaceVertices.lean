import ZeroFaceSchur

/- An exact integer test for both six-coordinate forms. In the
matrix of the scaled derivative, g,a,u,v are 100 times the
physical fields. The parabola has p=900t, q=(450t)^2. -/
set_option autoImplicit false
namespace PC3461.Projection.Zero.Face

structure Form where
  c11 : ℤ
  c12 : ℤ
  c13 : ℤ
  c14 : ℤ
  c15 : ℤ
  c22 : ℤ
  c23 : ℤ
  c24 : ℤ
  c25 : ℤ
  c33 : ℤ
  c34 : ℤ
  c35 : ℤ
  c44 : ℤ
  c45 : ℤ
  c55 : ℤ
  c66 : ℤ

def C : Form := ⟨
  -1117, 358, -1567, 38, 1173,
  -2000, -760, -1201, 1001,
  897, -1238, 100,
  -2000, -2000,
  1120,
  340⟩

def E : Form := ⟨
  -2000, -829, -2000, -519, 1129,
  -2000, -548, -1858, 936,
  1617, -628, -265,
  -2000, -2000,
  1499,
  1700⟩

def vertex (M : Form) (g a u v p q : ℤ) : Bool :=
  check6
    (-1134000000*M.c11 - 27000000*M.c13*p + 45000*M.c14*p*v)
    (2250000*M.c11*p - 2146500000*M.c12 - 13500000*M.c23*p + 22500*M.c24*p*v)
    (-100*M.c11*a*q - 100*M.c12*q*u + 600*M.c13*g*q - 20000*M.c13*q - 121500000*M.c13 - M.c14*g*q*v + 1000*M.c15*q*u - 13500000*M.c33*p + 22500*M.c34*p*v)
    (2250000*M.c12*p - 3159000000*M.c14 - 22500000*M.c15*p - 13500000*M.c34*p + 22500*M.c44*p*v)
    (22500*M.c14*g*p + 1903500000*M.c15 - 13500000*M.c35*p + 22500*M.c45*p*v)
    (4500000*M.c12*p - 3159000000*M.c22)
    (-100*M.c12*a*q + 2250000*M.c13*p - 100*M.c22*q*u + 600*M.c23*g*q - 20000*M.c23*q - 1134000000*M.c23 - M.c24*g*q*v + 1000*M.c25*q*u)
    (2250000*M.c14*p + 2250000*M.c22*p - 4171500000*M.c24 - 22500000*M.c25*p)
    (2250000*M.c15*p + 22500*M.c24*g*p + 891000000*M.c25)
    (-200*M.c13*a*q - 200*M.c23*q*u + 1200*M.c33*g*q - 40000*M.c33*q + 891000000*M.c33 - 2*M.c34*g*q*v + 2000*M.c35*q*u)
    (-100*M.c14*a*q + 2250000*M.c23*p - 100*M.c24*q*u + 600*M.c34*g*q - 20000*M.c34*q - 2146500000*M.c34 - 22500000*M.c35*p - M.c44*g*q*v + 1000*M.c45*q*u)
    (-100*M.c15*a*q - 100*M.c25*q*u + 22500*M.c34*g*p + 600*M.c35*g*q - 20000*M.c35*q + 2916000000*M.c35 - M.c45*g*q*v + 1000*M.c55*q*u)
    (4500000*M.c24*p - 5184000000*M.c44 - 45000000*M.c45*p)
    (2250000*M.c25*p + 22500*M.c44*g*p - 121500000*M.c45 - 22500000*M.c55*p)
    (45000*M.c45*g*p + 4941000000*M.c55)
    (891000000*M.c66)
    (-10000*M.c66*q)

def ends (l h : ℤ) (f : ℤ → Bool) := f l && f h

def simplex (l h : ℤ) (f : ℤ → ℤ → Bool) :=
  f (2*l) (l*l) && f (l+h) (l*h) && f (2*h) (h*h)

def tile (M : Form) (g₀ a₁ u₁ l h g₁ : ℤ) : Bool :=
  ends g₀ g₁ fun g => ends 0 a₁ fun a => ends 0 u₁ fun u => ends 0 (3*u₁) fun v =>
    simplex l h (vertex M g a u v)

def tilesC :=
  tile C 60 24 18 0 174 100 &&
  tile C 60 24 18 174 185 90 &&
  tile C 60 24 18 185 194 83 &&
  tile C 60 24 18 194 199 79 &&
  tile C 60 24 18 199 200 76

set_option maxHeartbeats 5000000 in
theorem checkedC : tilesC = true := by decide +kernel

def tilesE :=
  tile E 80 14 10 0 176 100 &&
  tile E 80 14 10 176 180 88

set_option maxHeartbeats 5000000 in
theorem checkedE : tilesE = true := by decide +kernel

#print axioms checkedC
#print axioms checkedE
end PC3461.Projection.Zero.Face
