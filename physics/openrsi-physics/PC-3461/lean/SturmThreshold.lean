import SturmGround

/- Each admissible resonance interval has a positive threshold.
At that threshold the graph can stop only on the boundary of the
Kerr inequalities. In particular b has a prescribed one-sided limit. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def cut (n : ℕ) := sSup (tilts n)
def edge (t : ℝ) := 1/(1+3*t)

variable {b t x : ℝ} {m n : ℕ}

theorem Region.iff_edge : Region b t ↔ 0<b ∧ |t|<1 ∧ b<edge |t| := by
  rw [edge,lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have v := h.width
    rw [abs_mul,abs_of_pos h.pos,mid] at v
    exact ⟨h.pos,h.small,by linarith⟩
  rintro ⟨p,s,l⟩
  exact ⟨p,s,by rw [abs_mul,abs_of_pos p,mid]; linarith⟩

theorem tilts_bounded (n : ℕ) : BddAbove (tilts n) :=
  ⟨1,fun t i => (le_abs_self t).trans (in_graph i).1.small.le⟩

theorem cut_le (n : ℕ) : cut n≤1 :=
  csSup_le (tilts_connected n).nonempty fun t i => (le_abs_self t).trans (in_graph i).1.small.le

theorem tilts_iff : t ∈ tilts n ↔ |t| < cut n := by
  constructor
  · intro i
    have j := lower_tilt (u:=|t|) i (abs_abs t).le
    obtain ⟨u,k,l⟩ := (((tilts_open n).eventually_mem j).filter_mono
      (show 𝓝[>] |t| ≤ 𝓝 |t| from nhdsWithin_le_nhds) |>.and
      (show ∀ᶠ u in 𝓝[>] |t|, |t| < u from self_mem_nhdsWithin)).exists
    exact l.trans_le (le_csSup (tilts_bounded n) k)
  intro l
  obtain ⟨u,i,k⟩ := exists_lt_of_lt_csSup (tilts_connected n).nonempty l
  exact lower_tilt i (k.le.trans (le_abs_self _))

theorem cut_pos (n : ℕ) : 0<cut n := by
  simpa using (tilts_iff (t:=0) (n:=n)).mp ⟨_,homogeneous n⟩

theorem cut_mono (l : m≤n) : cut m≤cut n :=
  csSup_le_csSup (tilts_bounded n) (tilts_connected m).nonempty (nested l)

theorem edge_pos (p : 0≤t) : 0<edge t := by unfold edge; positivity

theorem edge_cont (p : 0≤t) : ContinuousAt edge t := by unfold edge; fun_prop (disch := positivity)

theorem tilt_near (n : ℕ) : ∀ᶠ y in 𝓝[<] (cut n), 0<y ∧ y ∈ tilts n := by
  filter_upwards [Ioo_mem_nhdsLT (cut_pos n)] with y l
  exact ⟨l.1,tilts_iff.mpr (by rw [abs_of_pos l.1]; exact l.2)⟩

theorem edge_reached (q : cut n<1) (p : b<edge (cut n)) :
    ∃ t ∈ tilts n, b<graph n t := by
  by_contra! l
  let K := Icc (1-3*Sturm.mass n) b ×ˢ Icc (-(cut n)) (cut n)
  have v : Region b (cut n) := Region.iff_edge.mpr
    ⟨(homogeneous n).1.pos.trans_le ((homogeneous n).bound.trans
      ((homogeneous n).graph.ge.trans (l _ ⟨_,homogeneous n⟩))),
      by rw [abs_of_pos (cut_pos n)]; exact q,by rw [abs_of_pos (cut_pos n)]; exact p⟩
  have j : ∀ z ∈ K, Region z.1 z.2 := by
    intro z i
    exact v.rectangle ((homogeneous n).1.pos.trans_le i.1.1) i.1.2
      (by rw [abs_of_pos (cut_pos n)]; exact abs_le.mpr i.2)
  have c := (compact_tilts (isCompact_Icc.prod isCompact_Icc) n j).isClosed
  have a := c.mem_of_tendsto (show Tendsto (fun y => y) (𝓝[<] (cut n)) (𝓝 (cut n)) from
    tendsto_id.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [tilt_near n] with y i
      exact ⟨_,⟨⟨(in_graph i.2).bound,l _ i.2⟩,abs_le.mp (tilts_iff.mp i.2).le⟩,in_graph i.2⟩)
  obtain ⟨x,_,d⟩ := a
  exact (tilts_iff.mp (show cut n ∈ tilts n from ⟨x,d⟩)).not_ge (le_abs_self _)

theorem edge_limit (q : cut n<1) : Tendsto (graph n) (𝓝[<] (cut n)) (𝓝 (edge (cut n))) := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨y,i,j⟩ := edge_reached q h
    filter_upwards [tilt_near n,Ioo_mem_nhdsLT (tilts_iff.mp i)] with x k o
    exact j.trans ((in_graph i).strict (in_graph k.2) (by rw [abs_of_pos k.1]; exact o.1))
  intro a h
  have v := ((edge_cont (cut_pos n).le).eventually (gt_mem_nhds h)).filter_mono
    (show 𝓝[<] (cut n) ≤ 𝓝 (cut n) from nhdsWithin_le_nhds)
  filter_upwards [tilt_near n,v] with y i j
  have p := (Region.iff_edge.mp (in_graph i.2).1).2.2
  rw [abs_of_pos i.1] at p
  exact p.trans j

#print axioms tilts_iff
#print axioms cut_mono
#print axioms edge_limit
end PC3461.Bifurcation
end
