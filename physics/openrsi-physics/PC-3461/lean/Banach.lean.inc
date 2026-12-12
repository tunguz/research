namespace FP
section
local notation "I" => Icc (-1 : ℝ) 1
local notation "CI" => C(↥I, ℝ)

/-- Supremum norms on the compact interval, with the max metric on pairs.
Only restrictions to the interval enter the metric. -/
private def boxPairs : Set (CI × CI) :=
  Metric.closedBall (0 : CI) 1 ×ˢ Metric.closedBall (1 : CI) 0.5

private theorem boxPairs_closed : IsClosed boxPairs :=
  Metric.isClosed_closedBall.prod Metric.isClosed_closedBall

private def extendPair (f : CI) : ℝ → ℝ := IccExtend (by norm_num : (-1 : ℝ) ≤ 1) f

private theorem extendPair_val (f : CI) {x : ℝ} (hx : x ∈ I) :
    extendPair f x = f ⟨x, hx⟩ :=
  IccExtend_of_mem _ _ hx

private theorem extendPair_cont (f : CI) : ContinuousOn (extendPair f) I :=
  (f.continuous.comp continuous_projIcc).continuousOn

private theorem extendPair_box (p : ↥boxPairs) :
    Box (extendPair p.1.1) (extendPair p.1.2) := by
  refine ⟨extendPair_cont _, extendPair_cont _, ?_, ?_⟩
  · intro x hx
    have h : dist p.1.1 0 ≤ 1 := p.2.1
    have hd := (ContinuousMap.dist_le (by norm_num : (0 : ℝ) ≤ 1)).mp h ⟨x,hx⟩
    rw [extendPair_val _ hx]
    simpa [Real.dist_eq] using hd
  · intro x hx
    have h : dist p.1.2 1 ≤ 0.5 := p.2.2
    have hd := (ContinuousMap.dist_le (by norm_num : (0 : ℝ) ≤ 0.5)).mp h ⟨x,hx⟩
    rw [extendPair_val _ hx]
    simp only [Real.dist_eq, ContinuousMap.one_apply, abs_le] at hd
    constructor <;> linarith

private def restrictPair {a b : ℝ → ℝ} (h : Box a b) : ↥boxPairs := by
  refine ⟨(⟨Set.domRestrict I a, h.cg.domRestrict⟩, ⟨Set.domRestrict I b, h.cw.domRestrict⟩), ?_, ?_⟩
  · apply (ContinuousMap.dist_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro x
    change dist (a x) (0 : ℝ) ≤ 1
    rw [Real.dist_eq, sub_zero]
    exact h.gb x x.2
  · apply (ContinuousMap.dist_le (by norm_num : (0 : ℝ) ≤ 0.5)).mpr
    intro x
    change dist (b x) (1 : ℝ) ≤ 0.5
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h.wb x x.2]

private theorem extendPair_dist (p q : ↥boxPairs) (x : ℝ) (hx : x ∈ I) :
    |extendPair p.1.1 x - extendPair q.1.1 x| ≤ dist p q ∧
    |extendPair p.1.2 x - extendPair q.1.2 x| ≤ dist p q := by
  simp only [extendPair_val _ hx, ← Real.dist_eq, Subtype.dist_eq, Prod.dist_eq]
  exact ⟨(ContinuousMap.dist_apply_le_dist _).trans (le_max_left _ _),
    (ContinuousMap.dist_apply_le_dist _).trans (le_max_right _ _)⟩

private theorem restrictPair_dist {a b a' b' : ℝ → ℝ} {d : ℝ}
    (h : Box a b) (h' : Box a' b') (hd : 0 ≤ d)
    (hb : ∀ x ∈ I, |a x - a' x| ≤ d ∧ |b x - b' x| ≤ d) :
    dist (restrictPair h) (restrictPair h') ≤ d := by
  rw [Subtype.dist_eq, Prod.dist_eq, max_le_iff, ContinuousMap.dist_le hd,
    ContinuousMap.dist_le hd]
  constructor
  · intro x
    rw [Real.dist_eq]
    exact (hb x x.2).1
  · intro x
    rw [Real.dist_eq]
    exact (hb x x.2).2

/-- Banach's theorem for an iteration specified by a relation. We choose
one image for each input and restrict it to the interval. Outputs need
only agree there, so the relation need not prescribe off-interval values. -/
theorem fixed_in_box
    (step : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (maps : ∀ g w, Box g w → ∃ a b, Box a b ∧ step g w a b)
    (lip : ∀ g w a b g' w' a' b' d, Box g w → Box g' w' →
      step g w a b → step g' w' a' b' → 0 ≤ d →
      (∀ x ∈ I, |g x - g' x| ≤ d) → (∀ x ∈ I, |w x - w' x| ≤ d) →
      ∀ x ∈ I, |a x - a' x| ≤ 0.96*d ∧ |b x - b' x| ≤ 0.96*d) :
    ∃ g w a b, Box g w ∧ step g w a b ∧ EqOn g a I ∧ EqOn w b I := by
  let : CompleteSpace ↥boxPairs := boxPairs_closed.isComplete.completeSpace_coe
  have hs : Box (fun _ => 0) (fun _ => 1) := by
    exact ⟨continuousOn_const, continuousOn_const, by intros; norm_num, by intros; norm_num⟩
  let seed := restrictPair hs
  choose a b hab using fun p : ↥boxPairs => maps _ _ (extendPair_box p)
  let F := fun p => restrictPair (hab p).1
  have hc : ContractingWith ⟨0.96, by norm_num⟩ F := by
    refine ⟨show (0.96 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    refine restrictPair_dist _ _ (show 0 ≤ (0.96 : ℝ) * dist p q by positivity) ?_
    exact lip _ _ _ _ _ _ _ _ _ (extendPair_box p) (extendPair_box q)
      (hab p).2 (hab q).2 dist_nonneg
      (fun x hx => (extendPair_dist p q x hx).1)
      (fun x hx => (extendPair_dist p q x hx).2)
  obtain ⟨p, hp, _⟩ := hc.exists_fixedPoint seed (edist_ne_top _ _)
  refine ⟨_, _, a p, b p, extendPair_box p, (hab p).2, ?_, ?_⟩
  · intro x hx
    rw [extendPair_val _ hx]
    exact congrArg (fun q : ↥boxPairs => q.1.1 ⟨x,hx⟩) hp.eq.symm
  · intro x hx
    rw [extendPair_val _ hx]
    exact congrArg (fun q : ↥boxPairs => q.1.2 ⟨x,hx⟩) hp.eq.symm

#print axioms fixed_in_box
end
end FP
