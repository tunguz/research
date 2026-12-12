import MatchTest
import MatchOriginal

/- Every complete profile passes one fixed reader's test for every
volume coordinate sufficiently close to its second endpoint. A
countable family of readers suffices for all possible endpoint data. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

theorem cover : ∃ D : ℕ → Reader, ∀ b, positive b → ∃ n, b ∈ (D n).base := by
  obtain ⟨d,_⟩ := inverse (a:=(1,1,1,1)) (by norm_num [positive])
  have : Nonempty Reader := ⟨d⟩
  have c : {b | positive b} ⊆ ⋃ d : Reader, d.base := by
    intro b hb
    exact mem_iUnion.mpr (inverse hb)
  obtain ⟨D,hD⟩ := (IsLindelof.of_coe (s:={b | positive b})).indexed_countable_subcover
    Reader.base Reader.opened c
  exact ⟨D,fun _ u => mem_iUnion.mp (hD u)⟩

namespace Reader
variable {b : Data} {d : Reader} {a : Triple} {r x : ℝ}

theorem tube (h : b ∈ d.base) :
    ∀ᶠ t in 𝓝 (0:ℝ), (t,b) ∈ d.U ∧ measure d.F (t,b) ∈ d.V := by
  have c : ContinuousAt (fun t : ℝ => (t,b)) 0 := by fun_prop
  have a := (d.analytic _ h.1).continuousAt
  have u : ContinuousAt (measure d.F) (0,b) := by
    unfold measure datum
    fun_prop
  have v : measure d.F (0,b) ∈ d.V := by
    simp only [measure,datum,d.initial b h.1,axis]
    exact h.2
  exact (c.eventually (d.source.eventually_mem h.1)).and
    ((u.comp (f:=fun t => (t,b)) c).eventually (d.target.eventually_mem v))

theorem recorded (k : 0<a.2.2) (hk : a.2.2=b.2.2.2)
    (h : ∀ x ∈ Ioo 0 r, Can (input a) x ∧ Can b (r-x) ∧
      shot (input a) x=rev (shot b (r-x))) (hr : 0<r) (l : b ∈ d.base) :
    ∀ᶠ x in 𝓝[<] r, a ∈ d.domain x ∧ d.residual x a=0 ∧ d.restored x a=(r-x,b) := by
  have t : Tendsto (fun x => r-x) (𝓝[<] r) (𝓝 0) := by
    have c : ContinuousAt (fun x => r-x) r := by fun_prop
    simpa using c.continuousWithinAt.tendsto (s:=Iio r)
  filter_upwards [t.eventually (tube l),Ioo_mem_nhdsLT hr] with x hx i
  obtain ⟨u,v⟩ := hx
  obtain ⟨p,_,e⟩ := h x i
  have q := sub_pos.mpr i.2
  have f : Match.left x a = rev (d.F (r-x,b)) := by
    unfold Match.left
    rw [e,(d.valid _ u q).shot]
  have j : observed x a=measure d.F (r-x,b) := by
    simp only [observed,f,hk,measure,datum,rev,neg_neg]
  have o : d.restored x a=(r-x,b) := by rw [restored,j,d.left _ u]
  refine ⟨⟨k,p,?_,j.symm ▸ v,by rwa [o]⟩,?_,o⟩
  · have c := d.sign _ u
    rw [f]
    simp only [side,rev] at c ⊢
    linarith
  simp [residual,o,f,difference,rev]

theorem rational (k : 0<a.2.2) (hk : a.2.2=b.2.2.2)
    (h : ∀ x ∈ Ioo 0 r, Can (input a) x ∧ Can b (r-x) ∧
      shot (input a) x=rev (shot b (r-x))) (hr : 0<r) (l : b ∈ d.base) :
    ∃ x : ℚ, a ∈ d.domain x ∧ d.residual x a=0 ∧ d.output x a=(b.1,b.2.1) := by
  obtain ⟨s,hs,e⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (recorded k hk h hr l)
  obtain ⟨y,u,v⟩ := exists_rat_btwn (show s < r from hs)
  obtain ⟨i,j,m⟩ := e (show (y:ℝ) ∈ Ico s r from ⟨u.le,v⟩)
  exact ⟨y,i,j,by rw [output,m]⟩

#print axioms recorded
#print axioms rational
end Reader
#print axioms cover
end PC3461.Match
end
