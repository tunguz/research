import ZeroConeSchur

/- Scaled form of the right-hand variation test in zero_slope_cone.md.
Put p = 26t/5, q = (13t/5)^2. The other four variables g,a,u,v
normalize G,A,U,V to [0,1]. The five terms below pair C Z with
(8450 D - 2366 I) Z. -/
set_option autoImplicit false
namespace PC3461.Projection.Zero.Cone

def vertex (g a u v p q : ℤ) : Bool :=
  check5
    (-582660*p*v + 39214500*p + 9516052)
    (-852930*p*v + 3264625*p + 10793185)
    (603300*a*q + 89640*g*q*v - 6033000*g*q - 635310*p*v - 10959000*p + 2292750*q*u + 134460*q*v - 4022000*q + 1019577)
    (-1176435*p*v - 14249625*p + 6564636)
    (-323700*g*p - 1176435*p*v - 2601300*p + 11183744)
    (26509002 - 3916250*p)
    (361500*a*q + 262440*g*q*v - 2010000*g*q - 3267875*p + 2035650*q*u + 393660*q*v - 1340000*q + 3170440)
    (25379406 - 22862125*p)
    (-947700*g*p + 866450*p + 4298008)
    (1206600*a*q + 390960*g*q*v + 6744000*g*q + 852000*q*u + 586440*q*v + 4496000*q + 4179032)
    (149400*a*q + 361980*g*q*v - 3258000*g*q - 4615000*p - 2797800*q*u + 542970*q*v - 2172000*q + 9727302)
    (-422400*a*q - 705900*g*p + 361980*g*q*v + 651000*g*q - 1058850*p + 1682100*q*u + 542970*q*v + 434000*q + 2640456)
    (60619000*p + 43501952)
    (-1307150*g*p - 20183475*p + 1019577)
    (-2614300*g*p - 3921450*p + 25504466)

def ends (f : ℤ → Bool) := f 0 && f 1

def simplex (f : ℤ → ℤ → Bool) := f 0 0 && f 1 0 && f 2 1

def allVertices : Bool :=
  ends fun g => ends fun a => ends fun u => ends fun v =>
    simplex (vertex g a u v)

set_option maxHeartbeats 2000000 in
theorem checked : allVertices = true := by decide +kernel

noncomputable section
def c₁ (x y z s r : ℝ) := -2011*x-1205*y-2011*z-498*s+1408*r
def c₂ (x y z s r : ℝ) := -1205*x-2011*y-670*z-1458*s+1156*r
def c₃ (x y z s r : ℝ) := -2011*x-670*y+1124*z-1086*s+217*r
def c₄ (x y z s r : ℝ) := -498*x-1458*y-1086*z-2011*s-2011*r
def c₅ (x y z s r : ℝ) := 1408*x+1156*y+217*z-2011*s+1237*r

def score (g a u v p q x y z s r : ℝ) : ℝ :=
  2*(c₁ x y z s r * (-2366*x + 1625*p*y - 300*a*q*z)
   + c₂ x y z s r * (-6591*y - 150*u*q*z + 1625*p*s)
   + c₃ x y z s r * (-9750*p*x + (1859 + (2000 + 3000*g)*q)*z)
   + c₄ x y z s r * (585*p*v*x - 90*(3 + 2*g)*v*q*z - 10816*s + 325*p*(3 + 2*g)*r)
   + c₅ x y z s r * (1500*u*q*z - 16250*p*s + 10309*r))

def Nonzero (x y z s r : ℝ) : Prop :=
  ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ s = 0 ∧ r = 0)

set_option maxHeartbeats 3000000 in
theorem vertex_pos {g a u v p q : ℤ} (h : vertex g a u v p q = true)
    (x y z s r : ℝ) (hne : Nonzero x y z s r) :
    0 < score g a u v p q x y z s r := by
  unfold vertex at h
  have hh := sound5 h x y z s r hne
  push_cast at hh
  convert hh using 1
  simp only [q5, q4, q3, q2, q1, score, c₁, c₂, c₃, c₄, c₅]
  ring

#print axioms checked
#print axioms vertex_pos
end
end PC3461.Projection.Zero.Cone
