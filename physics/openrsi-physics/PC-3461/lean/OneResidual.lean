import OneVariance

/- A sufficient condition for the order-one error estimate. The variables
are absolute values and norm bounds as in ONE_CAPTURE.md §4. The
a posteriori comparison needs no convergence of the true iteration. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.One

/-- The variance estimate and the low-mean capture use different
bounds for the centered norm, mean, mode and squared z coefficient. -/
inductive Band where
  | variance
  | capture

def Band.N : Band → ℕ | .variance => 175000 | .capture => 218000
def Band.H : Band → ℕ | .variance => 107000 | .capture => 19600
def Band.V : Band → ℕ | .variance => 823000 | .capture => 810000
def Band.G : Band → ℕ | .variance => 782 | .capture => 770
def Band.limit (b : Band) : ℝ := b.N/1000000
def Band.mean (b : Band) : ℝ := b.H/1000000
def Band.ceiling (b : Band) : ℝ := b.V/1000000
def Band.k (b : Band) : ℝ := b.G/1000

variable (band : Band)

def F (band : Band) (s z x : ℝ) := min (305/100*band.limit) (81/100*s+68/100*z+305/100*x)+221/100*(band.mean)
def T (band : Band) (s z x : ℝ) := min (4*band.limit) (91/100*s+66/100*z+4*x)+23/10*(band.mean)
def D (band : Band) (s z x : ℝ) := min (14/10*band.limit) (34/100*s+18/100*z+14/10*x)

theorem monotone {s z x S Z X : ℝ} (hs : s ≤ S) (hz : z ≤ Z) (hx : x ≤ X) :
    F band s z x ≤ F band S Z X ∧ T band s z x ≤ T band S Z X ∧ D band s z x ≤ D band S Z X := by
  unfold F T D
  exact ⟨add_le_add_left (min_le_min le_rfl (by linarith)) _,
    add_le_add_left (min_le_min le_rfl (by linarith)) _, min_le_min le_rfl (by linarith)⟩

def eps : ℝ := 1/(10^20)
def tol : ℝ := 2/(10^18)

/-- Weighted maximum argument with nonnegative rows. -/
theorem compare {a b c d e f g i l m n x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hi : 0 ≤ i)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hu : a*l+b*m+c*n+1 ≤ l) (hv : d*l+e*m+f*n+1 ≤ m) (hw : g*l+i*m+1 ≤ n)
    (hx : x ≤ a*x+b*y+c*z+eps) (hy : y ≤ d*x+e*y+f*z+eps) (hz : z ≤ g*x+i*y+eps) :
    x ≤ eps*l ∧ y ≤ eps*m ∧ z ≤ eps*n := by
  let k := max (x/l) (max (y/m) (z/n))
  have qx : x ≤ k*l := (div_le_iff₀ hl).mp (le_max_left _ _)
  have qy : y ≤ k*m := (div_le_iff₀ hm).mp ((le_max_left _ _).trans (le_max_right _ _))
  have qz : z ≤ k*n := (div_le_iff₀ hn).mp ((le_max_right _ _).trans (le_max_right _ _))
  have bound : k ≤ eps := by
    by_contra! hk
    have h : 0 < k := lt_trans (by norm_num [eps]) hk
    apply (lt_irrefl k)
    change max _ (max _ _) < k
    refine max_lt ((div_lt_iff₀ hl).mpr ?_) (max_lt ((div_lt_iff₀ hm).mpr ?_)
      ((div_lt_iff₀ hn).mpr ?_))
    · linarith only [hx,hk,mul_le_mul_of_nonneg_left qx ha,mul_le_mul_of_nonneg_left qy hb,
        mul_le_mul_of_nonneg_left qz hc,mul_le_mul_of_nonneg_left hu h.le]
    · linarith only [hy,hk,mul_le_mul_of_nonneg_left qx hd,mul_le_mul_of_nonneg_left qy he,
        mul_le_mul_of_nonneg_left qz hf,mul_le_mul_of_nonneg_left hv h.le]
    · linarith only [hz,hk,mul_le_mul_of_nonneg_left qx hg,mul_le_mul_of_nonneg_left qy hi,
        mul_le_mul_of_nonneg_left hw h.le]
  exact ⟨qx.trans (mul_le_mul_of_nonneg_right bound hl.le),
    qy.trans (mul_le_mul_of_nonneg_right bound hm.le),
    qz.trans (mul_le_mul_of_nonneg_right bound hn.le)⟩

/-- A true profile together with errors in mode, warp and mean.
The two linear columns are bounded by p and r. The bound p+.067 on
the Taylor mode is used directly in the last three inequalities. -/
structure Profile (band : Band) (s z x v p r u w h : ℝ) : Prop where
  ns : 0 ≤ s
  nz : 0 ≤ z
  nx : 0 ≤ x
  nv : 0 ≤ v
  np : 0 ≤ p
  nr : 0 ≤ r
  nu : 0 ≤ u
  nw : 0 ≤ w
  nh : 0 ≤ h
  sz : s^2 + (band.k)*z^2 + x^2 ≤ band.limit^2
  initial : v ≤ band.ceiling
  colF : p^2 ≤ (754/1000*s)^2 + (266/1000*z)^2
  colT : r^2 ≤ (451/1000*s)^2 + (56/100*z)^2
  mode : v ≤ p + 76/100*x + F band s z x*v
  warp : x ≤ z*(r+83/100*x+193/1000*(band.mean)+T band s z x*v)
  diffF : u ≤ F band s z x*u+(76/100+305/100*(p+67/1000))*w+221/100*(p+67/1000)*h+eps
  diffT : w ≤ z*(T band s z x*u+(83/100+4*(p+67/1000))*w+
    (193/1000+23/10*(p+67/1000))*h)+eps
  diffD : h ≤ D band s z x*u+(54/100+14/10*(p+67/1000))*w+eps

/-- A certificate uses just one pair of comparison bounds, replacing
the 30 iterations in the search. -/
structure Bounds (band : Band) (s₀ S z₀ Z P R X₀ V X l m n : ℝ) : Prop where
  good : 0 ≤ s₀ ∧ 0 ≤ z₀ ∧ 0 ≤ P ∧ 0 ≤ R ∧ 0 ≤ X₀ ∧ 0 ≤ V ∧ 0 ≤ X
  init : band.limit^2 ≤ s₀^2+(band.k)*z₀^2+X₀^2
  p : (754/1000*S)^2+(266/1000*Z)^2 ≤ P^2
  r : (451/1000*S)^2+(56/100*Z)^2 ≤ R^2
  v : band.ceiling ≤ V ∨ P+76/100*X₀+F band S Z X₀*V ≤ V
  x : X₀ ≤ X ∨ Z*(R+83/100*X+193/1000*(band.mean)+T band S Z X₀*V) ≤ X
  weights : (0 < l ∧ l ≤ 200) ∧ (0 < m ∧ m ≤ 200) ∧ (0 < n ∧ n ≤ 200)
  first : F band S Z X*l+(76/100+305/100*(P+67/1000))*m+221/100*(P+67/1000)*n+1 ≤ l
  second : Z*(T band S Z X*l+(83/100+4*(P+67/1000))*m+
    (193/1000+23/10*(P+67/1000))*n)+1 ≤ m
  third : D band S Z X*l+(54/100+14/10*(P+67/1000))*m+1 ≤ n

variable {s z x v p r u w h s₀ S z₀ Z P R X₀ V X l m n : ℝ}
variable (A : Profile band s z x v p r u w h) (C : Bounds band s₀ S z₀ Z P R X₀ V X l m n)
include A C

theorem improve (hs : s₀ ≤ s) (hs' : s ≤ S) (hz : z₀ ≤ z) (hz' : z ≤ Z)
    (ht : Z ≤ 1/4) : p ≤ P ∧ x ≤ X := by
  obtain ⟨ns,nz,np,nr,nx₀,nv,_⟩ := C.good
  have xs : x ≤ X₀ := by
    apply (sq_le_sq₀ A.nx nx₀).mp
    have k : 0 ≤ band.k := by unfold Band.k; positivity
    linarith only [A.sz,C.init,(sq_le_sq₀ ns A.ns).mpr hs,
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ nz A.nz).mpr hz) k]
  have ss := (sq_le_sq₀ A.ns (A.ns.trans hs')).mpr hs'
  have zz := (sq_le_sq₀ A.nz (A.nz.trans hz')).mpr hz'
  have pp : p ≤ P := (sq_le_sq₀ A.np np).mp (by linarith only [ss,zz,A.colF,C.p])
  have rr : r ≤ R := (sq_le_sq₀ A.nr nr).mp (by linarith only [ss,zz,A.colT,C.r])
  obtain ⟨mf,mt,_⟩ := monotone band hs' hz' xs
  have vs : v ≤ V := by
    rcases C.v with d | d
    · exact A.initial.trans d
    by_contra! no
    have lt : F band S Z X₀ < 1 := by
      unfold F
      apply lt_of_le_of_lt (add_le_add_left (min_le_left _ _) _)
      cases band <;> norm_num [Band.limit,Band.mean,Band.N,Band.H]
    linarith only [A.mode,d,pp,xs,mul_le_mul_of_nonneg_right mf A.nv,
      mul_lt_mul_of_pos_left no (sub_pos.mpr lt)]
  refine ⟨pp,?_⟩
  rcases C.x with d | d
  · exact xs.trans d
  have nt : 0 ≤ T band S Z X₀ := by
    have := A.ns.trans hs'
    have hzZ := A.nz.trans hz'
    unfold T Band.limit Band.mean
    positivity
  have le : r+83/100*x+193/1000*(band.mean)+T band s z x*v ≤
      R+83/100*x+193/1000*(band.mean)+T band S Z X₀*V := by
    linarith only [rr,mul_le_mul mt vs A.nv nt]
  have mx := A.nx
  have hzv := mul_le_mul hz' le (by
    have := A.ns
    have := A.nz
    have := A.nv
    have := A.nr
    unfold T Band.limit Band.mean
    positivity) (A.nz.trans hz')
  by_contra! no
  have zlt : 0 < 1-83/100*Z := by linarith only [ht]
  linarith only [A.warp,hzv,d,mul_lt_mul_of_pos_left no zlt]

theorem fromBox (hs : s₀ ≤ s) (hs' : s ≤ S) (hz : z₀ ≤ z) (hz' : z ≤ Z)
    (ht : Z ≤ 1/4) : u ≤ tol ∧ w ≤ tol ∧ h ≤ tol := by
  obtain ⟨hp,hx⟩ := improve band A C hs hs' hz hz' ht
  obtain ⟨mf,mt,md⟩ := monotone band hs' hz' hx
  obtain ⟨⟨nl,ul⟩,⟨nm,um⟩,⟨nn,un⟩⟩ := C.weights
  have nS := A.ns.trans hs'
  have nZ := A.nz.trans hz'
  have nP := A.np.trans hp
  have nX := A.nx.trans hx
  have nf : 0 ≤ F band S Z X := by unfold F Band.limit Band.mean; positivity
  have nt : 0 ≤ T band S Z X := by unfold T Band.limit Band.mean; positivity
  have nd : 0 ≤ D band S Z X := by unfold D Band.limit; positivity
  have tf := mul_le_mul_of_nonneg_right mf A.nu
  have tt := mul_le_mul (mul_le_mul hz' mt (by
    have := A.ns
    have := A.nz
    have := A.nx
    unfold T Band.limit Band.mean
    positivity) nZ) le_rfl A.nu (mul_nonneg nZ nt)
  have td := mul_le_mul_of_nonneg_right md A.nu
  have zw := mul_le_mul_of_nonneg_right hz' A.nw
  have zh := mul_le_mul_of_nonneg_right hz' A.nh
  have zp := mul_le_mul hz' hp A.np nZ
  have pw := mul_le_mul_of_nonneg_right hp A.nw
  have ph := mul_le_mul_of_nonneg_right hp A.nh
  have zpw := mul_le_mul_of_nonneg_right zp A.nw
  have zph := mul_le_mul_of_nonneg_right zp A.nh
  have t2 := C.second
  rw [mul_add,mul_add,← mul_assoc Z _ l,← mul_assoc Z _ m,
    ← mul_assoc Z _ n] at t2
  obtain ⟨hu,hw,hh⟩ := compare (x := u) (y := w) (z := h)
    nf (by positivity) (by positivity) (mul_nonneg nZ nt)
    (by positivity) (by positivity) nd (by positivity)
    nl nm nn C.first t2 C.third
    (by linarith only [A.diffF,tf,pw,ph])
    (by linarith only [A.diffT,tt,zw,zh,zpw,zph])
    (by linarith only [A.diffD,td,pw])
  unfold eps at hu hw hh
  unfold tol
  exact ⟨by linarith only [hu,ul],by linarith only [hw,um],by linarith only [hh,un]⟩

#print axioms monotone
#print axioms compare
#print axioms improve
#print axioms fromBox
end PC3461.Projection.One
