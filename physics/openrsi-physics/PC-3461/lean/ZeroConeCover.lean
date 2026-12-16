import ZeroConeCorrect

/- Input-domain cover for the one-end argument of ORDER_ZERO_CONNECTIVITY.md.
This proves the top-level subdivision and the deduction from local results.
It does not check the interval evolution inside a box. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Cone

/-- Bounds on the physical jets in the unit-slope orientation W > 0. -/
structure Jet (g p D : ℝ) : Prop where
  gp : 0 < g
  gl : g < 1
  pp : 0 < p
  dp : 0 < D
  sign : D - 2*(1-g)*(p-g) < 0
  energy : g^2 * p ≤ 1/8
  axis : g/2 + 3*p/16 + D/48 ≤ 1

variable {g p D q w K : ℝ}

theorem Jet.bounds (h : Jet g p D) (hq : q = D/(p+D)) (hw : w = p+D) :
    (0 < g ∧ g < 1/2) ∧ (0 < q ∧ q < 2/3) ∧ (0 < w ∧ w < 16) := by
  have pg : g < p := by
    by_contra! le
    have h₁ := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*(1-g) by linarith only [h.gl]) (sub_nonpos.mpr le)
    linarith only [h.dp,h.sign,h₁]
  have d : D < 2*p := by
    have h₁ := mul_pos h.gp (sub_pos.mpr pg)
    linarith only [h.sign,h₁,h.gp]
  have hl : g < 1/2 := by
    by_contra! ge
    have a : 1/4 ≤ g^2 := by nlinarith only [ge]
    have e := mul_le_mul_of_nonneg_right a h.pp.le
    linarith only [ge,pg,h.energy,e]
  have wp := add_pos h.pp h.dp
  rw [hw,hq]
  exact ⟨⟨h.gp, hl⟩, ⟨div_pos h.dp wp, (div_lt_iff₀ wp).mpr (by linarith only [d])⟩,
    ⟨wp,by linarith only [d,h.axis,h.gp,h.dp]⟩⟩

def chain : ℕ → List ℕ → ℝ → Prop
  | _, [], _ => False
  | i, j :: tail, x => ((i : ℝ) ≤ x ∧ x ≤ j) ∨ chain j tail x

private def last : ℕ → List ℕ → ℕ
  | i, [] => i
  | _, j :: tail => last j tail

private theorem cover_chain (i : ℕ) (l : List ℕ) (x : ℝ)
    (lo : (i : ℝ) ≤ x) (hi : x < (last i l : ℝ)) : chain i l x := by
  induction l generalizing i with
  | nil => exact (not_lt_of_ge lo hi).elim
  | cons j tail ih =>
    rcases le_total x (j : ℝ) with a|a
    · exact Or.inl ⟨lo,a⟩
    · exact Or.inr (ih j a hi)

def grid (lo hi : ℕ) (x : ℝ) :=
  ∃ i : ℕ, lo ≤ i ∧ i < hi ∧ (i : ℝ) ≤ x ∧ x ≤ (i : ℝ) + 1

private theorem cover_grid {lo hi : ℕ} {x : ℝ}
    (a : (lo : ℝ) ≤ x) (b : x < (hi : ℝ)) : grid lo hi x := by
  have h := le_trans (Nat.cast_nonneg lo) a
  exact ⟨⌊x⌋₊,Nat.le_floor a,(Nat.floor_lt h).mpr b,Nat.floor_le h,(Nat.lt_floor_add_one x).le⟩

/-- The 54 closed intervals in w, grouped by mesh size. -/
def radial (w : ℝ) :=
  grid 0 48 (32*w) ∨ grid 0 5 (2*(w-3/2)) ∨ (4 ≤ w ∧ w ≤ 16)

theorem radial_cover (hw : 0 < w ∧ w < 16) : radial w := by
  rcases lt_or_ge w (3/2) with lo|lo
  · left
    apply cover_grid <;> norm_num <;> linarith only [lo, hw.1]
  right
  rcases lt_or_ge w 4 with hi|hi
  · left
    apply cover_grid <;> norm_num <;> linarith only [lo,hi]
  exact Or.inr ⟨hi, hw.2.le⟩

/-- Panels in zero_angular.cpp, written in increasing order. -/
def panel (g q : ℝ) :=
  (chain 1 [2,4,8,16,24,32,40,48,64] (128*g) ∧ 0 ≤ 128*q ∧ 128*q ≤ 86) ∨
  (0 ≤ 128*g ∧ 128*g ≤ 1 ∧
    (chain 0 [1,16,24,32,36,40,42,44] (128*q) ∨
     chain 58 [60,62,65,68,73,86] (128*q)))

theorem panels (hg : 0 < g ∧ g < 1/2) (hq : 0 < q ∧ q < 2/3) :
    panel g q ∨ (0 < 128*g ∧ 128*g < 1 ∧ 44 ≤ 128*q ∧ 128*q < 58) := by
  rcases le_or_gt 1 (128*g) with ge|lt
  · left
    left
    refine ⟨?_, by linarith only [hq.1], by linarith only [hq.2]⟩
    apply cover_chain <;> norm_num [last] <;> linarith only [ge,hg.2]
  have gp : 0 < 128*g := by linarith only [hg.1]
  rcases lt_or_ge (128*q) 44 with a|a
  · left
    right
    refine ⟨gp.le,lt.le,Or.inl ?_⟩
    apply cover_chain <;> norm_num [last] <;> linarith only [a,hq.1]
  rcases lt_or_ge (128*q) 58 with e|e
  · exact Or.inr ⟨gp,lt,a,e⟩
  left
  right
  refine ⟨gp.le,lt.le,Or.inr ?_⟩
  apply cover_chain <;> norm_num [last] <;> linarith only [e,hq.2]

def ridge (g q w : ℝ) :=
  grid 0 8 (1024*g) ∧ grid (44*8) (58*8) (1024*q) ∧
    grid 376 456 (512*(w+5*g/4+7*(q-3/8)/16))

theorem ridge_cover (hg : 0 < 128*g ∧ 128*g < 1)
    (hq : 44 ≤ 128*q ∧ 128*q < 58) (hw : 24 < 32*w ∧ 32*w < 27) :
    ridge g q w := by
  unfold ridge
  refine ⟨?_,?_,?_⟩ <;> apply cover_grid <;> norm_num <;>
    linarith only [hg.1,hg.2,hq.1,hq.2,hw.1,hw.2]

/-- A successful terminal test, including its analytic hypotheses. -/
structure Terminal (a d : ℝ) where
  G : ℝ → ℝ
  A : ℝ → ℝ
  b : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  s : ℝ → ℝ
  r : ℝ → ℝ
  l : ℝ → ℝ
  w₀ : ℝ
  k : ℝ
  j : ℝ
  κ : ℝ
  base : Return G A b U V w₀
  perturbation : Elapsed G A b U V x y z s r l w₀
  init : 0 < value (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
    (shiftS s l U G V b) (shiftR r l U V b) w₀
  cap : a = 0 → Cap (shiftX x l A b) (shiftY y l A b U) (shiftZ z l b G)
    (shiftS s l U G V b) (shiftR r l U V b) k
  rank : a = 0 → k = κ^2 * d * j

theorem Terminal.success {a d : ℝ} (t : Terminal a d) : a ≠ 0 ∨ d ≠ 0 :=
  terminal_test t.base t.perturbation t.init t.cap t.rank

/-- At an admissible match, X and Y denote the two fixed-K derivatives of
the divided shot. The last hypothesis gives either the direct derivative
test or a regular-terminal witness and the implication relating the two
angle conventions. The interval tests are inputs to this theorem. -/
theorem one_end {X Y : ℝ} (h : Jet g p D) (hq : q = D/(p+D)) (hw : w = p+D)
    (hK : K = 2*g*p*D)
    (upper : 99/100*(3267/117649) ≤ K → X ≠ 0 ∨ Y ≠ 0)
    (outer : 0 < K → K < 27498/1000000 → panel g q → radial w →
      0 < (g-3/14)*X + (q-4/11)*Y)
    (bracket : 0 ≤ 128*g → 128*g ≤ 1 → 44 ≤ 128*q → 128*q ≤ 62 →
      radial w → 24 < 32*w ∧ 32*w < 27)
    (narrow : ridge g q w → (X ≠ 0 ∨ Y ≠ 0) ∨
      ∃ a d, Nonempty (Terminal a d) ∧ (X = 0 → Y = 0 → a = 0 ∧ d = 0)) :
    X ≠ 0 ∨ Y ≠ 0 := by
  rcases le_or_gt (99/100*(3267/117649)) K with hk|hk
  · exact upper hk
  obtain ⟨hg,hq',hw'⟩ := h.bounds hq hw
  have l := radial_cover hw'
  rcases panels hg hq' with c|⟨gp,gl,ql,qh⟩
  · have hc := outer (by rw [hK]; exact mul_pos (mul_pos (mul_pos (by norm_num) h.gp) h.pp) h.dp)
      (by linarith only [hk]) c l
    by_contra! hn
    simp [hn.1,hn.2] at hc
  have cut := bracket gp.le gl.le ql (by linarith only [qh]) l
  rcases narrow (ridge_cover ⟨gp,gl⟩ ⟨ql,qh⟩ cut) with hn|⟨a,d,⟨t⟩,link⟩
  · exact hn
  by_contra! hh
  obtain ⟨ha,hd⟩ := link hh.1 hh.2
  exact t.success.elim (fun n => n ha) (fun n => n hd)

#print axioms Jet.bounds
#print axioms radial_cover
#print axioms panels
#print axioms ridge_cover
#print axioms Terminal.success
#print axioms one_end
end PC3461.Projection.Zero.Cone
