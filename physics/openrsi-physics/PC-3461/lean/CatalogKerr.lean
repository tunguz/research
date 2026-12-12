import CatalogRelation
import OriginalKerr

/- The exact Kerr polynomial works in either choice of the first axis. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

theorem polynomial (t : Twisted M) :
    (point t).onKerr ↔ ∃ μ s : ℝ, EqOn M.G (Kerr.G μ s) I := by
  obtain ⟨r,d,rep⟩ := normalized_iff.mp (admissible t)
  have test := Negative.affine_iff rep
  let α := (derivWithin M.Q I (-1))⁻¹
  have ha : 0 < α := inv_pos.mpr M.model.la
  obtain ⟨u,us⟩ := NegativeNormalization.unitSlope M.model
  obtain ⟨hr,hg,_,_⟩ := Negative.unique rep.reduced.2 u (rep.slope.trans us.symm)
    (by simpa [first] using rep.first) (by simpa [first] using rep.second)
  rw [← show (∃ μ s : ℝ, EqOn d.gamma (fun x => μ+s*x) (Icc 0 r)) ↔
    (point t).onKerr from test]
  change r = α*(1- -1) at hr
  change EqOn d.gamma (fun y => M.G (-1+y/α)) (Icc 0 r) at hg
  constructor
  · rintro ⟨μ,s,h⟩
    refine ⟨μ+s*α,s*α,fun x hx => ?_⟩
    have hx' : α*(x- -1) ∈ Icc 0 r := by
      rw [hr]
      exact ⟨mul_nonneg ha.le (sub_nonneg.mpr hx.1),
        mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) ha.le⟩
    have e := (hg hx').symm.trans (h hx')
    dsimp only at e
    rw [mul_div_cancel_left₀ _ ha.ne',add_sub_cancel] at e
    rw [e,Kerr.G]
    ring
  · rintro ⟨μ,s,h⟩
    refine ⟨μ-s,s/α,fun x hx => ?_⟩
    have hx' : -1+x/α ∈ I := by
      have u : x ≤ α*(1- -1) := hr ▸ hx.2
      have v := (div_le_iff₀ ha).mpr (u.trans_eq (mul_comm _ _))
      exact ⟨le_add_of_nonneg_right (div_nonneg hx.1 ha.le),by linarith⟩
    rw [hg hx]
    dsimp only
    rw [h hx',Kerr.G]
    ring

theorem reflected (t : Twisted M) :
    (point t).flip.onKerr ↔ (point t).onKerr := by
  obtain ⟨N,_,u,e⟩ := (point t).flip.gives
  obtain ⟨_,h⟩ := (reverse_point u t).mp e
  rw [← e,polynomial,polynomial]
  constructor
  · rintro ⟨μ,s,aff⟩
    refine ⟨μ,-s,fun x hx => ?_⟩
    have hx' : -x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have b := (h (-x) hx').1
    rw [neg_one_mul,neg_neg] at b
    rw [b,aff hx',Kerr.G,Kerr.G]
    ring
  · rintro ⟨μ,s,aff⟩
    refine ⟨μ,-s,fun x hx => ?_⟩
    have hx' : -x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [← (h x hx).1,neg_one_mul,aff hx',Kerr.G,Kerr.G]
    ring

theorem Point.invariant (X : Point) : X.flip.onKerr ↔ X.onKerr := by
  obtain ⟨_,_,t,rfl⟩ := X.gives
  exact reflected t

#print axioms polynomial
#print axioms reflected
#print axioms Point.invariant
end PC3461.Catalog
end
