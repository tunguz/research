import ZeroFaceVertices
import ZeroConeMatrix

/- The score is 2025000000 times the difference of the
energy derivative and (14/25) times the energy. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

def c1 (M : Form) (x y z s r : ℝ) :=
  M.c11*x + M.c12*y + M.c13*z + M.c14*s + M.c15*r
def c2 (M : Form) (x y z s r : ℝ) :=
  M.c12*x + M.c22*y + M.c23*z + M.c24*s + M.c25*r
def c3 (M : Form) (x y z s r : ℝ) :=
  M.c13*x + M.c23*y + M.c33*z + M.c34*s + M.c35*r
def c4 (M : Form) (x y z s r : ℝ) :=
  M.c14*x + M.c24*y + M.c34*z + M.c44*s + M.c45*r
def c5 (M : Form) (x y z s r : ℝ) :=
  M.c15*x + M.c25*y + M.c35*z + M.c45*s + M.c55*r

def score (M : Form) (g a u v p q x y z s r w : ℝ) : ℝ :=
  2*(c1 M x y z s r * (-100*a*q*z + 2250000*p*y - 567000000*x)
   + c2 M x y z s r * (2250000*p*s - 100*q*u*z - 1579500000*y)
   + c3 M x y z s r * (600*g*q*z - 13500000*p*x - 20000*q*z + 445500000*z)
   + c4 M x y z s r * (22500*g*p*r - g*q*v*z + 22500*p*v*x - 2592000000*s)
   + c5 M x y z s r * (-22500000*p*s + 1000*q*u*z + 2470500000*r)
   + M.c66 * w * (-10000*q*z + 445500000*w))

set_option maxHeartbeats 8000000 in
theorem vertex_pos {M : Form} {g a u v p q : ℤ} (h : vertex M g a u v p q = true)
    (x y z s r w : ℝ) (hne : Nonzero x y z s r w) :
    0 < score M g a u v p q x y z s r w := by
  unfold vertex at h
  have hh := sound6 h x y z s r w hne
  push_cast at hh
  convert hh using 1
  simp only [q6, Cone.q5, Cone.q4, Cone.q3, Cone.q2, Cone.q1, score, c1, c2, c3, c4, c5]
  ring

#print axioms vertex_pos
end PC3461.Projection.Zero.Face
