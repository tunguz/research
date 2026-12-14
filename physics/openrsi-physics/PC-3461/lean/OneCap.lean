import OneCapCells

/- Global order-one comparison and low-mean confinement, conditional
on the integrated matrix signs and analytic mode and entropy bounds.
Here h is the unshifted mean. Errors u,w,e are all nonnegative. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.One.Cap

def b : ℝ := 5/26
def δ : ℝ := (2/1000)*b^2
def cb : ℝ := (5+4*b)/((2+b)*(1+2*b))

variable {h χ c W Ω n s z x v p r u w e β : ℝ}

/-- The two signs are for the same nonzero trial vector. W is the
original nodal form, c is its positive diagonal weight, and Ω is
the mean of the unshifted correction. See ONE_COMPARISON §2. -/
structure Jacobi (h χ c W Ω : ℝ) : Prop where
  mult : 0 ≤ χ
  weight : 0 < c
  nodal : W ≤ 0
  correction : Ω ≤ 20*δ/(1-δ)
  sign : 0 ≤ W + c*(Ω-χ*(b*h-b*(196/10000))-15/10000)

theorem meanBound (A : Jacobi h χ c W Ω) : h < 196/10000 := by
  by_contra! bad
  have hΩ := A.correction
  have off : Ω < 15/10000 := hΩ.trans_lt (by norm_num [δ,b])
  have pos := mul_le_mul_of_nonneg_left bad (by norm_num [b] : 0 ≤ b)
  have hm := mul_nonneg A.mult (sub_nonneg.mpr pos)
  have neg : Ω-χ*(b*h-b*(196/10000))-15/10000 < 0 := by linarith only [hm,off]
  exact (add_neg_of_nonpos_of_neg A.nodal (mul_neg_of_pos_of_neg A.weight neg)).not_ge A.sign

/-- Scalar consequence of the entropy estimate. n includes the mean. -/
theorem entropySize (hh : h ≤ 196/10000)
    (entropy : n^2 ≤ 5/4*cb*(h+4/10000)) : n^2 ≤ (218/1000:ℝ)^2 := by
  unfold cb b at entropy
  linarith only [hh,entropy]

/-- Initial norm bounds and the squared radius restriction used in the
154-leaf check. The fourth component βz occurs also in x. -/
theorem start (ns : n^2 ≤ (218/1000:ℝ)^2) (nv : 0 ≤ v)
    (mode : v ≤ 108/100*n + (305/100*n+221/100*(196/10000))*v)
    (perturb : β^2 ≤ (408/1000)^2*n^2*(1+v^2))
    (cost : s^2+(z*(1+β))^2+x^2-(z*β)^2 ≤ n^2) :
    v ≤ Band.capture.ceiling ∧
    s^2+Band.capture.k*z^2+x^2 ≤ Band.capture.limit^2 ∧ s^2+z^2 ≤ (1/4:ℝ)^2 := by
  have nn : n ≤ 218/1000 := (le_abs_self _).trans
    ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs]))
  have vv : v ≤ 81/100 := by
    linarith only [mode,nn,mul_le_mul_of_nonneg_right nn nv]
  have v2 := (sq_le_sq₀ nv (by norm_num)).mpr vv
  have step := mul_le_mul ns (add_le_add_right v2 1)
    (by positivity) (by positivity : (0:ℝ) ≤ (218/1000)^2)
  have bl : |β| ≤ 115/1000 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [perturb,step]
  have sum : s^2+770/1000*z^2+x^2 ≤ (218/1000:ℝ)^2 := by
    linarith only [ns,cost,mul_le_mul_of_nonneg_right (abs_le.mp bl).1 (sq_nonneg z)]
  norm_num [Band.ceiling,Band.V,Band.limit,Band.N,Band.k,Band.G]
  exact ⟨by linarith only [vv], by linarith only [sum], by linarith only [sum,sq_nonneg x,sq_nonneg s]⟩

/-- The .075 box needs just two direct passes for the chart estimates. -/
theorem corner (A : Profile .capture s z x v p r u w e)
    (small : s^2+z^2 ≤ (75/1000:ℝ)^2) : v < 195/1000 ∧ x < 22/1000 := by
  have ss : s ≤ 75/1000 := (sq_le_sq₀ A.ns (by norm_num)).mp
    (by linarith only [small,sq_nonneg z])
  have zz : z ≤ 75/1000 := (sq_le_sq₀ A.nz (by norm_num)).mp
    (by linarith only [small,sq_nonneg s])
  have s2 := (sq_le_sq₀ A.ns (by norm_num)).mpr ss
  have z2 := (sq_le_sq₀ A.nz (by norm_num)).mpr zz
  have pp : p ≤ 60/1000 := (sq_le_sq₀ A.np (by norm_num)).mp
    (by linarith only [A.colF,s2,z2])
  have rr : r ≤ 54/1000 := (sq_le_sq₀ A.nr (by norm_num)).mp
    (by linarith only [A.colT,s2,z2])
  have fx (y : ℝ) (hy : T .capture s z x*v ≤ y) :
      x ≤ 75/1000*(54/1000+83/100*x+193/1000*(196/10000)+y) := by
    apply A.warp.trans
    have := A.ns
    have := A.nz
    have := A.nx
    have := A.nv
    have := A.nr
    apply mul_le_mul zz _ (by unfold T Band.limit Band.mean; positivity) (by norm_num)
    norm_num [Band.mean,Band.H]
    linarith only [hy,rr]
  have v0 := A.initial
  norm_num [Band.ceiling,Band.V] at v0
  have t0 : T .capture s z x ≤ 918/1000 := by
    unfold T
    apply le_trans (add_le_add_left (min_le_left _ _) _)
    norm_num [Band.mean,Band.limit,Band.N,Band.H]
  have x1 : x ≤ 65/1000 := by
    linarith only [fx _ (mul_le_mul t0 v0 A.nv (by norm_num))]
  obtain ⟨mf,mt,_⟩ := monotone .capture ss zz x1
  have f1 : F .capture s z x ≤ 354/1000 :=
    mf.trans (by norm_num [F,Band.mean,Band.limit,Band.N,Band.H,min_def])
  have t1 : T .capture s z x ≤ 423/1000 :=
    mt.trans (by norm_num [T,Band.mean,Band.limit,Band.N,Band.H,min_def])
  have vv : v ≤ 17/100 := by
    linarith only [A.mode,pp,x1,mul_le_mul_of_nonneg_right f1 A.nv]
  exact ⟨by linarith only [vv],by linarith only [fx _ (mul_le_mul t1 vv A.nv (by norm_num))]⟩

#print axioms meanBound
#print axioms entropySize
#print axioms start
#print axioms corner
end PC3461.Projection.One.Cap
