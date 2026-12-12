import LineDiameter

/- An injective arc is open at its internal points and at any endpoint with a one-sided coordinate. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

variable {a b t : ℝ} {f : ℝ → X} {x y : X}

def At (d : Cut X) (x : X) := ∀ᶠ y in 𝓝 x, d.f y = d.f x → x=y

theorem At.of_box [T2Space X] (l : Lifts X) (p : Patch f a b)
    (hx : f '' Icc a b ∈ 𝓝 x) :
    ∃ d : Cut X, At d x ∧ ∀ t ∈ Icc a b, d.f (f t) = unit a b t := by
  obtain ⟨d,h⟩ := p.cut l
  refine ⟨d,?_,h⟩
  have m := mem_of_mem_nhds hx
  unfold At
  filter_upwards [hx] with y hy
  obtain ⟨s,hs,rfl⟩ := m
  obtain ⟨r,hr,rfl⟩ := hy
  intro e
  rw [h _ hs,h _ hr] at e
  exact congrArg _ ((unit_strict p.lt).injective e.symm)

private theorem at_side (c : ContinuousOn f (Icc a b)) (n : InjOn f (Icc a b))
    (ht : t ∈ Ioo a b) (d : Cut X) (k : At d (f t)) :
    ∃ p q, p ∈ Icc a b ∧ q ∈ Icc a b ∧ d.f (f p) < d.f (f t) ∧ d.f (f t) < d.f (f q) := by
  have w := (c.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto.eventually k
  have z : ∀ᶠ s in 𝓝 t, s ∈ Icc a b ∧ (d.f (f s) = d.f (f t) → f t = f s) :=
    Eventually.and (eventually_mem_set.mpr (Icc_mem_nhds ht.1 ht.2)) w
  obtain ⟨u,⟨hu,eu⟩,lt⟩ := ((z.filter_mono (nhdsWithin_le_nhds (s:=Iio t))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨v,⟨hv,ev⟩,gt⟩ := ((z.filter_mono (nhdsWithin_le_nhds (s:=Ioi t))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change u < t at lt
  change t < v at gt
  have hi := Ioo_subset_Icc_self ht
  have nl : d.f (f u) ≠ d.f (f t) := fun e => lt.ne' (n hi hu (eu e))
  have nr : d.f (f v) ≠ d.f (f t) := fun e => gt.ne (n hi hv (ev e))
  have sub := Icc_subset_Icc hu.1 hv.2
  rcases mem_uIcc.mp (d.between (c.mono sub) (n.mono sub) ⟨lt.le,gt.le⟩) with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨u,v,hu,hv,l.lt_of_ne nl,r.lt_of_ne nr.symm⟩
  exact ⟨v,u,hv,hu,l.lt_of_ne nr,r.lt_of_ne nl.symm⟩

theorem middle (c : ContinuousOn f (Icc a b)) (n : InjOn f (Icc a b))
    (ht : t ∈ Ioo a b) (d : Cut X) (k : At d (f t)) :
    d.f (f t) ∈ Ioo 0 1 ∧ f '' Icc a b ∈ 𝓝 (f t) := by
  obtain ⟨p,q,hp,hq,l,r⟩ := at_side c n ht d k
  refine ⟨⟨lt_of_le_of_lt (d.bounds _).1 l,lt_of_lt_of_le r (d.bounds _).2⟩,?_⟩
  have w := d.cont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds l r)
  apply mem_of_superset w
  intro z hz
  change d.f z ∈ Ioo (d.f (f p)) (d.f (f q)) at hz
  obtain ⟨u,hu,e⟩ := isPreconnected_Icc.intermediate_value hp hq
    (d.cont.comp_continuousOn c) (Ioo_subset_Icc_self hz)
  have u0 : d.f z ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_lt (d.bounds _).1 hz.1,lt_of_lt_of_le hz.2 (d.bounds _).2⟩
  exact ⟨u,hu,(d.unique u0 e.symm).symm⟩

theorem end_open (c : ContinuousOn f (Icc a b)) (n : InjOn f (Icc a b)) (hx : x ∈ f '' Icc a b)
    (h : a < b) (d : Cut X) (k : At d x) (z : d.f x = 0) :
    f '' Icc a b ∈ 𝓝 x := by
  obtain ⟨p,hp,rfl⟩ := hx
  have sub (u) (hu : u ∈ Icc a b) (e : 0 < d.f (f u)) : f '' Icc a b ∈ 𝓝 (f p) := by
    have m := d.cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show d.f (f p) < d.f (f u) by rwa [z]))
    filter_upwards [m,k] with y hy he
    change d.f y < d.f (f u) at hy
    rcases (d.bounds y).1.eq_or_lt with e|e
    · exact ⟨p,hp,he (e.symm.trans z.symm)⟩
    have w : d.f y ∈ Icc (d.f (f p)) (d.f (f u)) := ⟨z.trans_le e.le,hy.le⟩
    obtain ⟨s,hs,es⟩ := isPreconnected_Icc.intermediate_value hp hu (d.cont.comp_continuousOn c) w
    exact ⟨s,hs,(d.unique ⟨e,lt_of_lt_of_le hy (d.bounds _).2⟩ es.symm).symm⟩
  have w := (c p hp).tendsto.eventually k
  have v : ∀ᶠ u in 𝓝[Icc a b] p, u ∈ Icc a b ∧ (d.f (f u) = d.f (f p) → f p = f u) :=
    Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) w
  rcases hp.2.eq_or_lt with e|e
  · subst p
    obtain ⟨u,⟨hu,eu⟩,lt⟩ := ((v.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h))).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact sub u hu ((d.bounds _).1.lt_of_ne fun e => (show u < b from lt).ne'
      (n hp hu (eu (e.symm.trans z.symm))))
  obtain ⟨u,⟨hu,eu⟩,gt⟩ := ((v.filter_mono (nhdsWithin_le_of_mem
    (mem_of_superset (Icc_mem_nhdsGT e) (Icc_subset_Icc_left hp.1)))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact sub u hu ((d.bounds _).1.lt_of_ne fun e => (show p < u from gt).ne
    (n hp hu (eu (e.symm.trans z.symm))))

#print axioms At.of_box
#print axioms middle
#print axioms end_open
end PC3461.Line
end
