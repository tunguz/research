import NegativeAffine
import NegativeJet
import NegativeLens
import NegativeReversal
import NegativeSection
import NegativeNormalization
import NegativeReduction
import NegativeJunction
import NegativeMean
import NegativeUniqueness

/- Implicit classification at the level of the original smooth orbit data.
The analytic shooting charts and passage to geometric isometry are proved
in MATCHING.md and NEGATIVE.md. -/
open Set BiaxialHorizon Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Negative
open PositiveReduction PositiveTwist NegativeNormalization

variable {Λ c K a b r k l : ℝ} {G P W g p w : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

/-- The smooth scalar problem depends only on restrictions to the interval. -/
theorem System.congr (h : System Λ c K a b G P W)
    (hg : EqOn g G I) (hp : EqOn p P I) (hw : EqOn w W I) :
    System Λ c K a b g p w := by
  have ev {x : ℝ} (hx : x ∈ J) : w =ᶠ[𝓝 x] W :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ hy => hw hy
  have eg {x : ℝ} (hx : x ∈ J) : g =ᶠ[𝓝 x] G :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ hy => hg hy
  have ep {x : ℝ} (hx : x ∈ J) : p =ᶠ[𝓝 x] P :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ hy => hp hy
  have ha := left_mem_Icc.mpr h.ordered.le
  have hb := right_mem_Icc.mpr h.ordered.le
  refine ⟨h.ordered, h.cg.congr hg, h.cp.congr hp, h.cq.congr hw,
    fun x hx => (hg hx).symm ▸ h.pg x hx, fun x hx => (hp hx).symm ▸ h.pp x hx,
    fun x hx => (hw (Ioo_subset_Icc_self hx)).symm ▸ h.pq x hx,
    (hw ha).trans h.qa, (hw hb).trans h.qb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [derivWithin_congr hw (hw ha)]
    exact h.la
  · rw [derivWithin_congr hw (hw hb)]
    exact h.lb
  · intro x hx
    rw [hg (Ioo_subset_Icc_self hx)]
    exact (h.acc x hx).congr_of_eventuallyEq (ev hx).deriv
  · intro x hx
    rw [hg (Ioo_subset_Icc_self hx), hp (Ioo_subset_Icc_self hx)]
    exact (h.u x hx).congr_of_eventuallyEq ((ev hx).mul ((eg hx).deriv.div (eg hx)))
  · intro x hx
    rw [hg (Ioo_subset_Icc_self hx), hp (Ioo_subset_Icc_self hx)]
    exact (h.v x hx).congr_of_eventuallyEq ((ev hx).mul ((ep hx).deriv.div (ep hx)))

/-- Equivalence with actual orbit data, including both ends. The sign of
the conserved twist can be reversed by a constant angular reflection. -/
theorem classification (hl : Λ < 0) :
    (∃ (d : OrbitData) (k : ℝ), RegularSphericalData a b d ∧ VacuumEquations Λ a b d ∧
      EqOn d.gamma G I ∧ EqOn d.g11 P I ∧ EqOn (Q d) W I ∧
      (∀ x ∈ J, twist d x = k) ∧ k^2 = K) ↔
    0 < K ∧ ∃ c : ℝ, 0 < c ∧ System Λ c K a b G P W := by
  constructor
  · rintro ⟨d, k, reg, vac, hg, hp, hw, ht, hk⟩
    obtain ⟨c,l,hc,hn,ht',h⟩ := necessary hl reg vac
    obtain ⟨x,hx⟩ := exists_between reg.interval_nonempty
    have he := (ht x hx).symm.trans (ht' x hx)
    subst k
    subst K
    exact ⟨sq_pos_of_ne_zero hn, c, hc, h.congr hg.symm hp.symm hw.symm⟩
  · rintro ⟨hK, c, _, h⟩
    obtain ⟨d, reg, vac, hg, hp, hw, ht⟩ := realize h hK
    exact ⟨d, Real.sqrt K, reg, vac, fun x _ => congrFun hg x, fun x _ => congrFun hp x,
      hw, ht, Real.sq_sqrt hK.le⟩

/-- The parameter set defined by the smooth scalar boundary problem.
MATCHING.md reduces membership further to one analytic scalar test. -/
def Admissible (g₀ p₀ K : ℝ) : Prop :=
  0 < K ∧ ∃ (r : ℝ) (G P W : ℝ → ℝ), System (-1) 1 K 0 r G P W ∧
    G 0 = g₀ ∧ P 0 = p₀ ∧ derivWithin W (Icc 0 r) 0 = 1

/-- Normalized representatives in the original variables. The equation
for Q'' fixes the free multiplicative constant in the warp factor. -/
structure Represents (g₀ p₀ K r : ℝ) (d : OrbitData) : Prop where
  reg : RegularSphericalData 0 r d
  vac : VacuumEquations (-1) 0 r d
  first : d.gamma 0 = g₀
  second : d.g11 0 = p₀
  slope : derivWithin (Q d) (Icc 0 r) 0 = 1
  acc : ∀ x ∈ Ioo 0 r, HasDerivAt (deriv (Q d)) (-2+6*d.gamma x) x
  rotation : ∀ x ∈ Ioo 0 r, twist d x ^ 2 = K

variable {g₀ p₀ t : ℝ} {d e : OrbitData}

theorem Represents.reduced (rep : Represents g₀ p₀ K r d) :
    (∃ k : ℝ, k ≠ 0 ∧ k^2 = K ∧ ∀ x ∈ Ioo 0 r, twist d x = k) ∧
    System (-1) 1 K 0 r d.gamma d.g11 (Q d) := by
  obtain ⟨c,k,_,hn,ht,h⟩ := necessary (by norm_num : (-1:ℝ) < 0) rep.reg rep.vac
  obtain ⟨x,hx⟩ := exists_between rep.reg.interval_nonempty
  have he := (h.acc x hx).unique (rep.acc x hx)
  have hc : c = 1 := by linarith
  have hk := rep.rotation x hx
  rw [ht x hx] at hk
  rw [hc,hk] at h
  exact ⟨⟨k,hn,hk,ht⟩,h⟩

/-- Every original negative-sign solution gives admissible normalized data. -/
theorem parameters (hl : Λ < 0) (reg : RegularSphericalData a b d)
    (vac : VacuumEquations Λ a b d) :
    ∃ c k : ℝ, 0 < c ∧ k ≠ 0 ∧ (∀ x ∈ J, twist d x = k) ∧
      System Λ c (k^2) a b d.gamma d.g11 (Q d) ∧
      Admissible (-Λ*d.gamma a/c) (-Λ*d.g11 a/c^2) ((-Λ)^3*k^2/c^6) := by
  obtain ⟨c,k,hc,hn,ht,h⟩ := necessary hl reg vac
  obtain ⟨h',hs⟩ := unitSlope (normalize h hl hc)
  have nl : 0 < -Λ := neg_pos.mpr hl
  exact ⟨c,k,hc,hn,ht,h, by positivity, _,_,_,_,h', by simp, by simp, hs⟩

theorem range (ha : Admissible g₀ p₀ K) :
    0 < g₀ ∧ g₀ < 1 ∧ 0 < p₀ ∧ 0 < K ∧ K < 32/729 := by
  obtain ⟨hk, r, G, P, W, h, rfl, rfl, _⟩ := ha
  have hl := left_mem_Icc.mpr h.ordered.le
  exact ⟨h.pg 0 hl, NegativeBound.warp_lt h 0 hl, h.pp 0 hl, hk, NegativeBound.sharp h⟩

theorem normalized_iff : Admissible g₀ p₀ K ↔ ∃ (r : ℝ) (d : OrbitData), Represents g₀ p₀ K r d := by
  constructor
  · rintro ⟨hk,r,G,P,W,h,hg,hp,hs⟩
    obtain ⟨d,reg,vac,eg,ep,ew,ht⟩ := realize h hk
    have hh := h.congr (fun x _ => congrFun eg x) (fun x _ => congrFun ep x) ew
    refine ⟨r,d,reg,vac,(congrFun eg 0).trans hg,(congrFun ep 0).trans hp,?_,?_,?_⟩
    · rw [derivWithin_congr ew (ew (left_mem_Icc.mpr h.ordered.le))]
      exact hs
    · intro x hx
      exact (hh.acc x hx).congr_deriv (by ring)
    · intro x hx
      rw [ht x hx, Real.sq_sqrt hk.le]
  · rintro ⟨r,d,rep⟩
    obtain ⟨⟨k,hn,hk,_⟩,h⟩ := rep.reduced
    exact ⟨hk ▸ sq_pos_of_ne_zero hn,r,d.gamma,d.g11,Q d,h,rep.first,rep.second,rep.slope⟩

/-- Each admissible triple fixes the normalized interval, warp and
full angular metric up to a constant change of the second generator. -/
theorem unique_gram (hd : Represents g₀ p₀ K r d) (he : Represents g₀ p₀ K t e) :
    r = t ∧ EqOn e.gamma d.gamma (Icc 0 r) ∧ EqOn e.g11 d.g11 (Icc 0 r) ∧
      ∃ σ τ : ℝ, σ^2 = 1 ∧ ∀ x ∈ Icc 0 r,
        e.g12 x = σ*d.g12 x + τ*d.g11 x ∧
        e.g22 x = d.g22 x + 2*σ*τ*d.g12 x + τ^2*d.g11 x := by
  obtain ⟨⟨k,_,hk,tk⟩,sd⟩ := hd.reduced
  obtain ⟨⟨l,_,hl,tl⟩,se⟩ := he.reduced
  obtain ⟨rt,eg,ep,ew⟩ := unique sd se (hd.slope.trans he.slope.symm)
    (hd.first.trans he.first.symm) (hd.second.trans he.second.symm)
  subst t
  have ed : EqOn e.determinant d.determinant (Icc 0 r) := by
    intro x hx
    have hq := ew hx
    unfold Q at hq
    rw [← eg hx] at hq
    exact (mul_left_cancel₀ (hd.reg.gamma_positive x hx).ne' hq).symm
  obtain ⟨σ,τ,hs,_,eq⟩ := PositiveUnique.gram hd.reg he.reg eg.symm ep.symm ed tk tl
    (hl.trans hk.symm)
  exact ⟨rfl,eg.symm,ep.symm,σ,τ,hs,eq⟩

/-- The non-affine family is nonempty at *each* negative value of Λ. -/
theorem non_affine (hl : Λ < 0) :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧ VacuumEquations Λ (-1) 1 d ∧
      ¬ ∃ u v : ℝ, EqOn d.gamma (fun x => u + v*x) (Icc (-1) 1) := by
  obtain ⟨e,reg,vac,_,_,na⟩ := PC3461.non_affine_exists
  obtain ⟨c,k,_,hk,_,h⟩ := necessary (by norm_num : (-1:ℝ) < 0) reg vac
  let L := (-Λ)⁻¹
  have lp : 0 < L := inv_pos.mpr (neg_pos.mpr hl)
  have hr := scale h lp zero_lt_one
  have he : -1/L = Λ := by simp [L, div_eq_mul_inv]
  rw [he] at hr
  obtain ⟨d,r,v,hg,_,_,_⟩ := realize hr (by positivity)
  refine ⟨d,r,v,?_⟩
  rintro ⟨u,w,aff⟩
  apply na
  refine ⟨u/L,w/L,?_⟩
  intro x hx
  have eq := aff hx
  rw [hg] at eq
  dsimp only at eq
  rw [div_one] at eq
  field_simp
  linarith

/-- Relation between the ordered triples recorded at opposite axes.
K is common. The volume scale is fixed at the first axis only. -/
def Opposite (K : ℝ) (X Y : ℝ × ℝ) : Prop :=
  0 < K ∧ ∃ (r : ℝ) (G P W : ℝ → ℝ), System (-1) 1 K 0 r G P W ∧
    derivWithin W (Icc 0 r) 0 = 1 ∧ (G 0, P 0) = X ∧ (G r, P r) = Y

/-- Reflection with a fresh choice of the unit first slope. -/
theorem Opposite.symm {X Y : ℝ × ℝ} (rel : Opposite K X Y) : Opposite K Y X := by
  obtain ⟨hk,r,G,P,W,h,_,rfl,rfl⟩ := rel
  have hr := (NegativeReversal.reflect h).1
  let α := (derivWithin (fun x => W (0+r-x)) (Icc 0 r) 0)⁻¹
  have hα : 0 < α := inv_pos.mpr hr.la
  obtain ⟨hs,eq⟩ := rebase hr hα
  refine ⟨hk,_,_,_,_,hs,?_,?_,?_⟩
  · exact eq.trans (inv_mul_cancel₀ hr.la.ne')
  · simp
  · simp [mul_div_cancel_left₀ _ hα.ne']

/-- The relation is the graph of an involution on the admissible pairs. -/
theorem opposite_iff (X : ℝ × ℝ) :
    Admissible X.1 X.2 K ↔ ∃! Y, Opposite K X Y := by
  constructor
  · rintro ⟨hk,r,G,P,W,h,hg,hp,hs⟩
    refine ⟨(G r,P r), ⟨hk,r,G,P,W,h,hs,Prod.ext hg hp,rfl⟩, ?_⟩
    rintro Y ⟨_,t,g,p,w,h',hs',e,rfl⟩
    obtain ⟨rt,eg,ep,_⟩ := unique h h' (hs.trans hs'.symm)
      (hg.trans (congrArg Prod.fst e).symm) (hp.trans (congrArg Prod.snd e).symm)
    subst t
    have hi := right_mem_Icc.mpr h.ordered.le
    exact Prod.ext (eg hi).symm (ep hi).symm
  · rintro ⟨_,⟨hk,r,G,P,W,h,hs,rfl,_⟩,_⟩
    exact ⟨hk,r,G,P,W,h,rfl,rfl,hs⟩

/-- A scalar equality decides affinity of every normalized representative. -/
theorem affine_iff (rep : Represents g₀ p₀ K r d) :
    (∃ m s : ℝ, EqOn d.gamma (fun x => m+s*x) (Icc 0 r)) ↔
      K = 4*g₀*p₀*(1-g₀)*(p₀-g₀) := by
  rw [NegativeAffine.affine_iff rep.reg rep.vac,
    NegativeJet.second_zero_iff rep.reduced.2 rep.slope, rep.first, rep.second]

/-- There are admissible triples off the affine locus. The witness comes
from the original fixed point, with both scales fixed at the left axis. -/
theorem off_locus : ∃ g₀ p₀ K : ℝ, Admissible g₀ p₀ K ∧ K ≠ 4*g₀*p₀*(1-g₀)*(p₀-g₀) := by
  obtain ⟨d,reg,vac,_,_,na⟩ := PC3461.non_affine_exists
  obtain ⟨c,k,hc,hk,_,h⟩ := necessary (by norm_num : (-1:ℝ) < 0) reg vac
  have norm := scale h zero_lt_one hc
  rw [div_one, div_self hc.ne'] at norm
  let α := (derivWithin (fun y => Q d y/c) (Icc (-1) 1) (-1))⁻¹
  have ha : 0 < α := inv_pos.mpr norm.la
  obtain ⟨hs,sl⟩ := unitSlope norm
  have kp : 0 < 1^3*k^2/c^6 := by positivity
  obtain ⟨e,re,ve,eg,ep,ew,et⟩ := realize hs kp
  have se := hs.congr (fun x _ => congrFun eg x) (fun x _ => congrFun ep x) ew
  have rep : Represents (e.gamma 0) (e.g11 0) (1^3*k^2/c^6) (α*(1- -1)) e := by
    refine ⟨re,ve,rfl,rfl,?_,?_,?_⟩
    · rw [derivWithin_congr ew (ew (left_mem_Icc.mpr hs.ordered.le))]
      exact sl
    · intro x hx
      exact (se.acc x hx).congr_deriv (by ring)
    · intro x hx
      rw [et x hx, Real.sq_sqrt kp.le]
  refine ⟨_,_,_,normalized_iff.mpr ⟨_,_,rep⟩, ?_⟩
  intro eq
  obtain ⟨m,s,aff⟩ := (affine_iff rep).mpr eq
  apply na
  refine ⟨c*(m+s*α),c*s*α,?_⟩
  intro x hx
  have hy : α*(x - -1) ∈ Icc 0 (α*(1- -1)) :=
    ⟨mul_nonneg ha.le (sub_nonneg.mpr hx.1), mul_le_mul_of_nonneg_left
      (sub_le_sub_right hx.2 _) ha.le⟩
  have he := aff hy
  rw [eg] at he
  change 1*d.gamma (-1 + α*(x - -1)/α)/c = m+s*(α*(x - -1)) at he
  rw [mul_div_cancel_left₀ _ ha.ne', show -1 + (x - -1) = x by ring, one_mul] at he
  rw [(div_eq_iff hc.ne').mp he]
  ring

#check affine_iff
#check off_locus
#check NegativeLens.classify
#check NegativeLens.flip_iff
#print axioms affine_iff
#print axioms off_locus
#check classification
#check parameters
#check range
#check normalized_iff
#check unique_gram
#check non_affine
#check opposite_iff
#check NegativeSection.near_axis
#check NegativeJunction.glue
#print axioms System.congr
#print axioms classification
#print axioms Represents.reduced
#print axioms parameters
#print axioms range
#print axioms normalized_iff
#print axioms unique_gram
#print axioms non_affine
#print axioms Opposite.symm
#print axioms opposite_iff
end PC3461.Negative
end
