import OneResidual

/- Certificate checker for the order-one residual bound. Row data and
axis intervals use units of 10⁻⁶. Multipliers use units of 10⁻⁴.
All comparisons in checkLeaf are on naturals, with no rounded operations. -/
set_option autoImplicit false
namespace PC3461.Projection.One.Grid

def f (band : Band) (s z x : ℕ) := min (3050*band.N) (810*s+680*z+3050*x)+2210*band.H
def t (band : Band) (s z x : ℕ) := min (4000*band.N) (910*s+660*z+4000*x)+2300*band.H
def d (band : Band) (s z x : ℕ) := min (1400*band.N) (340*s+180*z+1400*x)
def checkLeaf (band : Band) (s₀ S z₀ Z P R X₀ V X l m n : ℕ) : Bool :=
  decide (
    1000*band.N^2 ≤ 1000*s₀^2 + band.G*z₀^2 + 1000*X₀^2 ∧
    (754*S)^2+(266*Z)^2 ≤ (1000*P)^2 ∧
    (451*S)^2+(560*Z)^2 ≤ (1000*R)^2 ∧
    (band.V ≤ V ∨ 10^9*P + 760*10^6*X₀ + f band S Z X₀*V ≤ 10^9*V) ∧
    (X₀ ≤ X ∨ Z*((1000*R+830*X+193*band.H)*10^6 + t band S Z X₀*V) ≤ 10^15*X) ∧
    (0 < l ∧ l ≤ 2000000) ∧ (0 < m ∧ m ≤ 2000000) ∧ (0 < n ∧ n ≤ 2000000) ∧
    f band S Z X*l + (760*10^6+3050*(P+67000))*m + 2210*(P+67000)*n+10^13 ≤ 10^9*l ∧
    Z*(t band S Z X*l+(830*10^6+4000*(P+67000))*m+(193*10^6+2300*(P+67000))*n)
       +10^19 ≤ 10^15*m ∧
    d band S Z X*l+(540*10^6+1400*(P+67000))*m+10^13 ≤ 10^9*n)

noncomputable def val (i : ℕ) : ℝ := i / 1000000
noncomputable def wt (i : ℕ) : ℝ := i / 10000

variable (band : Band)

theorem f_eq (s z x : ℕ) : (f band s z x : ℝ) = 10^9 * F band (val s) (val z) (val x) := by
  unfold f F Band.limit Band.mean val
  push_cast
  rw [mul_add (10^9 : ℝ) (min _ _),mul_min_of_nonneg _ _ (by norm_num)]
  congr 1
  · congr 1 <;> ring
  · ring

theorem t_eq (s z x : ℕ) : (t band s z x : ℝ) = 10^9 * T band (val s) (val z) (val x) := by
  unfold t T Band.limit Band.mean val
  push_cast
  rw [mul_add (10^9 : ℝ) (min _ _),mul_min_of_nonneg _ _ (by norm_num)]
  congr 1
  · congr 1 <;> ring
  · ring

theorem d_eq (s z x : ℕ) : (d band s z x : ℝ) = 10^9 * D band (val s) (val z) (val x) := by
  unfold d D Band.limit val
  push_cast
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  congr 1 <;> ring

private theorem weight {k : ℕ} (h : 0 < k ∧ k ≤ 2000000) :
    0 < wt k ∧ wt k ≤ 200 := by
  have a : 0 < (k : ℝ) := by exact_mod_cast h.1
  have b : (k : ℝ) ≤ 2000000 := by exact_mod_cast h.2
  unfold wt
  constructor <;> linarith only [a,b]

set_option maxHeartbeats 1200000 in
theorem leaf {s₀ S z₀ Z P R X₀ V X l m n : ℕ}
    (h : checkLeaf band s₀ S z₀ Z P R X₀ V X l m n = true) :
    Bounds band (val s₀) (val S) (val z₀) (val Z) (val P) (val R)
      (val X₀) (val V) (val X) (wt l) (wt m) (wt n) := by
  unfold checkLeaf at h
  obtain ⟨h₀,hp,hr,hv,hx,hl,hm,hn,h1,h2,h3⟩ := of_decide_eq_true h
  refine ⟨?_,?_,?_,?_,?_,?_,⟨weight hl,weight hm,weight hn⟩,?_,?_,?_⟩
  · unfold val
    exact ⟨by positivity,by positivity,by positivity,by positivity,
      by positivity,by positivity,by positivity⟩
  · rw [← Nat.cast_le (α := ℝ)] at h₀
    push_cast at h₀
    unfold Band.limit Band.k val
    linarith only [h₀]
  · rw [← Nat.cast_le (α := ℝ)] at hp
    push_cast at hp
    unfold val
    linarith only [hp]
  · rw [← Nat.cast_le (α := ℝ)] at hr
    push_cast at hr
    unfold val
    linarith only [hr]
  · rcases hv with hv | hv
    · left
      rw [← Nat.cast_le (α := ℝ)] at hv
      unfold val Band.ceiling
      linarith only [hv]
    · right
      rw [← Nat.cast_le (α := ℝ)] at hv
      push_cast at hv
      rw [f_eq] at hv
      unfold val at *
      linarith only [hv]
  · rcases hx with hx | hx
    · left
      rw [← Nat.cast_le (α := ℝ)] at hx
      unfold val
      linarith only [hx]
    · right
      rw [← Nat.cast_le (α := ℝ)] at hx
      push_cast at hx
      rw [t_eq] at hx
      unfold val at *
      unfold Band.mean
      linarith only [hx]
  · rw [← Nat.cast_le (α := ℝ)] at h1
    push_cast at h1
    rw [f_eq] at h1
    unfold val wt at *
    linarith only [h1]
  · rw [← Nat.cast_le (α := ℝ)] at h2
    push_cast at h2
    rw [t_eq] at h2
    unfold val wt at *
    linarith only [h2]
  · rw [← Nat.cast_le (α := ℝ)] at h3
    push_cast at h3
    rw [d_eq] at h3
    unfold val wt at *
    linarith only [h3]

#print axioms leaf
end PC3461.Projection.One.Grid
