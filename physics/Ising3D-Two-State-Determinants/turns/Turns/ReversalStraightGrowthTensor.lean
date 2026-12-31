import Turns.ReversalStraightGrowth

/-!
# Finite normalized determinant windows at infinity

Variables 0,...,5 are p,E,ℓ',B,q,ρ. Variable 6 is Y⁻¹. Variables
7,...,9 mark W_j, 10,...,12 mark V_j and 13,...,15 mark V_j⁻¹.
On active sites we divide by the parameter-free straight factor
1−Y+YV. Its ratio to −Y is expanded at V=0. This absorbs the
term of parameter degree zero before forming the logarithm.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Finset MvPolynomial Tensor

variable {K : Type*} [CommRing K]

def wi (j : Fin 3) : Fin 16 := ⟨7+j.val,by omega⟩
def vi (j : Fin 3) : Fin 16 := ⟨10+j.val,by omega⟩
def zi (j : Fin 3) : Fin 16 := ⟨13+j.val,by omega⟩

def geom {R : Type*} [CommRing R] (z : R) (N : ℕ) := ∑ k ∈ range N, z^k

theorem Good.geom {f : Ring K} (h : Good f) (N : ℕ) : Good (geom f N) :=
  Good.sum _ _ fun i _ => h.pow i

def data (K : Type*) [CommRing K] : State (Ring K) :=
  ⟨X 5, X 5 * X 6, X 0, X 1, X 4, X 3, X 2 - 2*X 4, X 6,
   C (Y K)*X 5, 2*(C (Y K)*X 0), C (Y K)*X 1, C (Y K)*X 2⟩

def ratio (K : Type*) [CommRing K] : Ring K := - C (Y K * LaurentPolynomial.T (-1))

def axis (K : Type*) [CommRing K] (m N : ℕ) (j : Fin 3) : Site (Ring K) :=
  if j.val < m then
    ⟨true, 1+(data K).a-X (vi j), 0, X (zi j), ratio K * geom (ratio K * X (vi j)) N⟩
  else
    let w := X (wi j) * X 6
    ⟨false,w,X (wi j),geom (w-(data K).a) N,0⟩

def determinant (K : Type*) [CommRing K] (m N : ℕ) : Ring K :=
  let i := axis K m N
  Tensor.value (data K) (i 0) (i 1) (i 2)


structure Ready (s : State (Ring K)) : Prop where
  ρ : Good s.ρ
  a : Good s.a
  p : Good s.p
  E : Good s.E
  q : Good s.q
  B : Good s.B
  ℓ : Good s.ℓ
  T : Good s.T
  r : Good s.r
  d : Good s.d
  e : Good s.e
  c : Good s.c

structure Axis (i : Site (Ring K)) : Prop where
  w : Good i.w
  W : Good i.W
  z : Good i.z
  u : Good i.u

theorem ready : Ready (data K) :=
  ⟨Good.var _,(Good.var _).mul (Good.var _),Good.var _,Good.var _,Good.var _,Good.var _,
   (Good.var _).sub (Good.two.mul (Good.var _)),Good.var _,
   Good.yx 5 (by simp [wd]),
   Good.two.mul (Good.yx 0 (by simp [wd])),
   Good.yx 1 (by simp [wd]),
   Good.yx 2 (by simp [wd])⟩

theorem axial (m N : ℕ) (j : Fin 3) : Axis (axis K m N j) := by
  rw [axis]
  split
  · have hx : Good (ratio K) := Good.yt.neg
    exact ⟨(Good.one.add ready.a).sub (Good.var _),Good.zero,Good.var _,
      hx.mul ((hx.mul (Good.var _)).geom _)⟩
  · have hw : Good (X (wi j)*X 6 : Ring K) := (Good.var _).mul (Good.var _)
    exact ⟨hw,Good.var _,(hw.sub ready.a).geom _,Good.zero⟩

variable {i j k : Site (Ring K)} {s : State (Ring K)}

theorem Axis.phase (hi : Axis i) : Good (Tensor.phase i) :=
  ((hi.w.sub Good.two).pow 2).mul hi.z

theorem Axis.excess (h : Ready s) (hi : Axis i) : Good (Tensor.excess s i) :=
  ((hi.W.mul hi.w).sub (Good.four.mul h.ρ)).mul hi.z

theorem Ready.H (h : Ready s) (hi : Axis i) : Good (Tensor.H s i) := by
  have hp := h.p.add ((Good.two.mul h.ρ).mul h.E)
  rw [Tensor.H]
  split
  · exact (((((h.T.neg.add hi.w).sub h.ρ).sub (hp.mul hi.phase)).add
      (Good.two.mul h.p))).mul hi.u
  · exact (((((Good.one.add h.r).sub hi.W).add h.d).add
      ((Good.eight.mul h.ρ).mul h.e))).add (hp.mul (hi.excess h))

theorem Ready.U (h : Ready s) (hi : Axis i) : Good (Tensor.U s i) := by
  have hq := h.q.sub (h.ρ.mul h.E)
  rw [Tensor.U]
  split
  · exact ((((h.B.mul hi.w).add h.ℓ).add (hq.mul hi.phase)).sub
      (Good.two.mul h.q)).neg.mul hi.u
  · exact (((h.B.mul hi.W).add h.c).sub ((Good.four.mul h.ρ).mul h.e)).add
      (hq.mul (hi.excess h))

theorem Ready.cross (h : Ready s) (hi : Axis i) (hj : Axis j) :
    Good (Tensor.cross s i j) := by
  have hw := (hi.w.sub hj.w).pow 2
  rw [Tensor.cross]
  apply ((((Good.one.sub h.a).pow 2).mul hi.z).mul hj.z).mul
  split_ifs
  · exact (((h.E.mul hw).mul hi.u).mul hj.u).neg
  · exact (h.e.mul hw).mul hi.u
  · exact (h.e.mul hw).mul hj.u
  · exact (h.E.mul ((hi.W.sub hj.W).pow 2)).neg

theorem Ready.value (h : Ready s) (hi : Axis i) (hj : Axis j) (hk : Axis k) :
    Good (Tensor.value s i j k) := by
  have a := h.H hi
  have b := h.H hj
  have c := h.H hk
  have u := h.U hi
  have v := h.U hj
  have w := h.U hk
  have h₀ := ((a.mul b).mul c).sub ((a.mul v).mul w)
  have h₁ := (h₀.sub ((b.mul w).mul u)).sub ((c.mul u).mul v)
  have h₂ := h₁.sub (((Good.two.mul u).mul v).mul w)
  have h₃ := h₂.add ((h.cross hi hj).mul (c.add w))
  exact (h₃.add ((h.cross hj hk).mul (a.add u))).add ((h.cross hk hi).mul (b.add v))

theorem Good.determinant (m N : ℕ) : Good (Jet.determinant K m N) :=
  ready.value (axial m N 0) (axial m N 1) (axial m N 2)

end Turns.Reversal.Straight.Infinity.Jet
