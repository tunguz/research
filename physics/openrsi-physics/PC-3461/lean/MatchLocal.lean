import MatchLocalNecessary

/- One fixed rational matching position and one fixed reader work on
a full open neighborhood of every admissible triple. This is stronger
than the countable union statement alone. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open Negative

def Exact (i : Index) (z : Triple) :=
  z ∈ domain i ∧ (Admissible z.1 z.2.1 z.2.2 ↔ residual i z=0) ∧
    ∀ b, Opposite z.2.2 (z.1,z.2.1) b ↔ residual i z=0 ∧ oppositeData i z=b

namespace Local
variable {d : Reader} {a : Triple} {b : Data} {r x : ℝ}

theorem approach (hk : a.2.2=b.2.2.2)
    (h : ∀ x ∈ Ioo 0 r, Can (input a) x ∧ Can b (r-x) ∧
      shot (input a) x=rev (shot b (r-x))) (hr : 0<r) (l : b ∈ d.base) :
    Tendsto (fun x => scene x a) (𝓝[<] r) (𝓝 (axisState b)) := by
  have t : Tendsto (fun x => r-x) (𝓝[<] r) (𝓝 0) := by
    have c : ContinuousAt (fun x => r-x) r := by fun_prop
    simpa using c.continuousWithinAt.tendsto (s:=Iio r)
  have j := t.prodMk_nhds (tendsto_const_nhds (x:=b))
  have f : Tendsto (fun x => d.F (r-x,b)) (𝓝[<] r) (𝓝 (axis b)) := by
    rw [← d.initial b l.1]
    exact (d.analytic _ l.1).continuousAt.tendsto.comp j
  have u : Tendsto (fun x => (b.2.2.2,d.F (r-x,b))) (𝓝[<] r) (𝓝 (axisState b)) :=
    tendsto_const_nhds.prodMk_nhds f
  apply u.congr'
  filter_upwards [t.eventually (Reader.tube l),Ioo_mem_nhdsLT hr] with x hx i
  have e := (h x i).2.2
  have v := (d.valid _ hx.1 (sub_pos.mpr i.2)).shot
  simp only [scene,left,e,rev,neg_neg,hk,v]

theorem correct (i : Index) (h : a ∈ domain i)
    (u : Guard (charts i.1) (scene i.2 a)) : Exact i a := by
  have e : Admissible a.1 a.2.1 a.2.2 ↔ residual i a=0 :=
    ⟨fun d => necessary d h.2.1 u,fun d => (admissible _ _ _).mpr ⟨i,h,d⟩⟩
  refine ⟨h,e,fun b => ⟨fun v => ?_,fun o => (opposite _ _ _ b).mpr ⟨i,h,o⟩⟩⟩
  have ad : Admissible a.1 a.2.1 a.2.2 := by
    obtain ⟨j,m,t,_⟩ := (opposite _ _ _ _).mp v
    exact (admissible _ _ _).mpr ⟨j,m,t⟩
  have z := e.mp ad
  have p := (opposite a.1 a.2.1 a.2.2 (oppositeData i a)).mpr ⟨i,h,z,rfl⟩
  exact ⟨z,((opposite_iff (K:=a.2.2) (a.1,a.2.1)).mp ad).unique p v⟩

theorem near (k : 0<a.2.2) (hk : a.2.2=b.2.2.2)
    (h : ∀ x ∈ Ioo 0 r, Can (input a) x ∧ Can b (r-x) ∧
      shot (input a) x=rev (shot b (r-x))) (hr : 0<r)
    (p : positive b) (n : ℕ) (l : b ∈ (charts n).base) :
    ∃ x : ℚ, ∀ᶠ z in 𝓝 a, Exact (n,x) z ∧ Guard (charts n) (scene x z) := by
  have t := approach hk h hr l
  have j := t.eventually (eventually_eventually_nhds.mpr (guard_near p l))
  have v := Reader.recorded k hk h hr l
  obtain ⟨s,hs,e⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (j.and v)
  obtain ⟨y,u,v⟩ := exists_rat_btwn (show s<r from hs)
  obtain ⟨m,q,_⟩ := e (show (y:ℝ) ∈ Ico s r from ⟨u.le,v⟩)
  have c : ContinuousAt (scene y) a := by
    have f := (Reader.regularity q).1.continuousAt
    unfold scene rev
    fun_prop
  refine ⟨y,?_⟩
  filter_upwards [((charts n).domain_open y).eventually_mem q,c.eventually m] with z i g
  exact ⟨Local.correct (n,y) i g,g⟩

#print axioms near
end Local

theorem local_test {a : Triple} (h : Admissible a.1 a.2.1 a.2.2) :
    ∃ i, ∀ᶠ z in 𝓝 a, Exact i z := by
  obtain ⟨k,r,g,p,q,d,hg,hp,s⟩ := h
  have u := both (a:=input a) d hg hp rfl s
  obtain ⟨n,l⟩ := cover.choose_spec _ u.1
  obtain ⟨y,m⟩ := Local.near (a:=a) k rfl u.2 d.ordered u.1 n l
  exact ⟨(n,y),m.mono fun _ d => d.1⟩

#print axioms local_test
end PC3461.Match
end
