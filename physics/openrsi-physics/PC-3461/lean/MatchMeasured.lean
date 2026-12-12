import MatchTopology

/- The same analytic chart recovers the full scale information at the
other axis. This records the length in the normalization Q'(0)=1 and
the signed inward slope at the right axis. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def endData (i : Index) : Triple → Input := (charts i.1).restored i.2
def length (i : Index) (z : Triple) := (i.2:ℝ)+(endData i z).1
def slope (i : Index) (z : Triple) := (endData i z).2.2.2.1

theorem measurements (i : Index) : AnalyticOnNhd ℝ (length i) (domain i) ∧
    AnalyticOnNhd ℝ (slope i) (domain i) := by
  have a : AnalyticOnNhd ℝ (endData i) (domain i) := fun z hz =>
    (Reader.regularity (d:=charts i.1) (a:=z) (x:=i.2) hz).2.2
  exact ⟨fun _ hz => analyticAt_const.add (analyticAt_fst.comp (a _ hz)),
    fun _ hz => analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp (a _ hz))))⟩

def Decodes (i : Index) (z : Triple) :=
  ∀ (r : ℝ) (g p q : ℝ → ℝ), Negative.System (-1) 1 z.2.2 0 r g p q →
    g 0=z.1 → p 0=z.2.1 → derivWithin q (Icc 0 r) 0=1 →
    length i z=r ∧ oppositeData i z=(g r,p r) ∧ slope i z = -derivWithin q (Icc 0 r) r

namespace Local
variable {a : Triple} {i : Index}

theorem recover (h : a ∈ domain i) (u : Guard (charts i.1) (scene i.2 a)) :
    Decodes i a := by
  intro r g p q d hg hp s
  let x := (i.2:ℝ)
  let b := (g r,p r,-derivWithin q (Icc 0 r) r,a.2.2)
  let m := charts i.1
  have z : a ∈ m.domain x := h
  have e := z.2.1
  have j : x ∈ Ioo 0 r := ⟨e.choose_spec.time,inside d hg hp rfl s e⟩
  obtain ⟨_,⟨w,l⟩,eq⟩ := (both (a:=input a) d hg hp rfl s).2 x j
  obtain ⟨dr,dl,_⟩ := NegativeReversal.reflect d
  have t := tail dr (by simp) (by simp) rfl dl z.1 (sub_lt_self _ j.1) l
  have v : (b.2.2.2,w (r-x)) = scene x a := by simp [b,scene,left,eq,l.shot,rev]
  have b₀ : (r-x,b) ∈ m.U := u _ _ _ t v
  have f : m.F (r-x,b)=w (r-x) :=
    (m.valid _ b₀ (sub_pos.mpr j.2)).shot.symm.trans l.shot
  have o : observed x a = measure m.F (r-x,b) := by
    change datum (scene x a).1 (scene x a).2 = _
    rw [← v,measure,f]
  have y : m.restored x a=(r-x,b) := by rw [Reader.restored,o,m.left _ b₀]
  change x+(m.restored x a).1 = r ∧ m.output x a=(g r,p r) ∧
    (m.restored x a).2.2.2.1= -derivWithin q (Icc 0 r) r
  simp [Reader.output,y,b]

theorem refined (h : Negative.Admissible a.1 a.2.1 a.2.2) :
    ∃ i, ∀ᶠ z in 𝓝 a, Exact i z ∧ Decodes i z := by
  obtain ⟨k,r,g,p,q,d,hg,hp,s⟩ := h
  have j := both (a:=input a) d hg hp rfl s
  obtain ⟨n,l⟩ := cover.choose_spec _ j.1
  obtain ⟨y,m⟩ := near (a:=a) k rfl j.2 d.ordered j.1 n l
  exact ⟨(n,y),m.mono fun _ b => ⟨b.1,recover b.1.1 b.2⟩⟩

#print axioms refined
end Local
#print axioms measurements
end PC3461.Match
end
