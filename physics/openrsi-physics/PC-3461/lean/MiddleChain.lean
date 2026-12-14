import MiddlePolynomial
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Composition of Taylor enclosures on a nonuniform partition. All time
variables in Solves and the final trajectory are in the original ODE
parameter. Each Taylor polynomial still uses a normalized step in [0,1]. -/
open Set Real
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Middle

def Solves (m a b : ℝ) (X : ℝ → State) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt X (flow m (X t)) (Icc a b) t

variable {m a b c : ℝ} {X Y Z : ℝ → State}

theorem solves_point (m a : ℝ) (x : State) : Solves m a a (fun _ => x) := by
  intro t _
  rw [Icc_self,hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact HasFDerivWithinAt.singleton

theorem solves_congr (hd : Solves m a b X) (he : EqOn Y X (Icc a b)) :
    Solves m a b Y := by
  intro t ht
  rw [he ht]
  exact (hd t ht).congr_of_mem (fun _ h => he h) ht

/-- At the shared endpoint both one-sided derivatives have the same
value. Taking the union of the two domains gives the full derivative. -/
theorem solves_union (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Solves m a b X) (hr : Solves m b c X) : Solves m a c X := by
  intro t ht
  rcases lt_trichotomy t b with h|rfl|h
  · apply (hl t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio b,Iio_mem_nhds h,fun _ hu => ⟨hu.2.1,le_of_lt hu.1⟩⟩
  · have hunion := (hl t ⟨hab,le_rfl⟩).union (hr t ⟨le_rfl,hbc⟩)
    rw [Icc_union_Icc_eq_Icc hab hbc] at hunion
    exact hunion
  apply (hr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioi b,Ioi_mem_nhds h,fun _ hu => ⟨le_of_lt hu.1,hu.2.2⟩⟩

theorem glue_steps (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Solves m a b X) (hr : Solves m b c Y) (he : X b = Y b) :
    ∃ Z, Solves m a c Z ∧ EqOn Z X (Icc a b) ∧ EqOn Z Y (Icc b c) := by
  let Z := fun t => if t ≤ b then X t else Y t
  have hleft : EqOn Z X (Icc a b) := fun _ ht => ite_eq_left ht.2
  have hright : EqOn Z Y (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h
    · exact (ite_eq_left le_rfl).trans he
    exact ite_eq_right h.not_ge
  exact ⟨Z,solves_union hab hbc (solves_congr hl hleft) (solves_congr hr hright),hleft,hright⟩

def localTime (a b t : ℝ) : ℝ := (t-a)/(b-a)

theorem local_mem (hab : a < b) : MapsTo (localTime a b) (Icc a b) (Icc 0 1) := by
  intro t ht
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
    (div_le_one₀ (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩

theorem local_start (a b : ℝ) : localTime a b a = 0 := by simp [localTime]

theorem local_end (hab : a < b) : localTime a b b = 1 :=
  div_self (sub_pos.mpr hab).ne'

theorem unscale_step (hab : a < b)
    (hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt X ((b-a) • flow m (X z)) (Icc 0 1) z) :
    Solves m a b (X ∘ localTime a b) := by
  intro t ht
  have hder : HasDerivAt (localTime a b) (1/(b-a)) t :=
    ((hasDerivAt_id' t).sub_const a).div_const (b-a)
  have h := (hd _ (local_mem hab ht)).scomp t hder.hasDerivWithinAt (local_mem hab)
  rw [one_div,inv_smul_smul₀ (sub_pos.mpr hab).ne'] at h
  exact h

/-- A finite Taylor check at x supplies an enclosure at every physical time,
and a separate inclusion in the next starting box at the right endpoint.
The admissible set may depend on time and on the incoming exact state. -/
def Linked (m a b : ℝ) (input output : Set State)
    (allowed : State → ℝ → Set State) : Prop :=
  a < b ∧ ∀ x ∈ input, ∃ (n : ℕ) (L D R : ℝ) (w : State),
    Checks m (b-a) L D R n w (jet m (b-a) x n) ∧
    (∀ t ∈ Icc a b, ∀ y : State,
      ‖y - candidate n (jet m (b-a) x n) (localTime a b t)‖ ≤
        exp ((b-a)*L)*((b-a)*D)/(n+1) → y ∈ allowed x t) ∧
    ∀ y : State, ‖y - candidate n (jet m (b-a) x n) 1‖ ≤
      exp ((b-a)*L)*((b-a)*D)/(n+1) → y ∈ output

theorem linked_step {input output : Set State} {allowed : State → ℝ → Set State}
    (h : Linked m a b input output allowed) {x : State} (hx : x ∈ input) :
    ∃ X, Solves m a b X ∧ X a = x ∧ X b ∈ output ∧ ∀ t ∈ Icc a b, X t ∈ allowed x t := by
  obtain ⟨n,L,D,R,w,checks,boxes,last⟩ := h.2 x hx
  obtain ⟨X,hX,hd,err⟩ := polynomial_step checks
  refine ⟨X ∘ localTime a b,unscale_step h.1 hd,?_,?_,?_⟩
  · rw [Function.comp_apply,local_start,hX]
  · rw [Function.comp_apply,local_end h.1]
    exact last _ (err 1 ⟨zero_le_one,le_rfl⟩)
  exact fun t ht => boxes t ht _ (err _ (local_mem h.1 ht))

variable {N : ℕ} {time : ℕ → ℝ} {box : ℕ → Set State}
  {allowed : ℕ → State → ℝ → Set State}

theorem chain_order
    (links : ∀ k < N, Linked m (time k) (time (k+1)) (box k) (box (k+1)) (allowed k))
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) : time i ≤ time j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (links k hj).1.le

/-- The endpoint inclusions propagate through any finite number of
positive steps. There is one trajectory on the entire interval,
including every join. It satisfies all intermediate checks, even
those at non-mesh times. -/
theorem chain_steps
    (links : ∀ k < N, Linked m (time k) (time (k+1)) (box k) (box (k+1)) (allowed k))
    {x : State} (hx : x ∈ box 0) :
    ∃ X, Solves m (time 0) (time N) X ∧ X (time 0) = x ∧
      (∀ j ≤ N, X (time j) ∈ box j) ∧
      ∀ k < N, ∀ t ∈ Icc (time k) (time (k+1)), X t ∈ allowed k (X (time k)) t := by
  induction N with
  | zero =>
    refine ⟨fun _ => x,solves_point _ _ _,rfl,?_,?_⟩
    · intro j hj
      have : j = 0 := by omega
      simpa [this] using hx
    intro k hk
    omega
  | succ n ih =>
    have prev : ∀ k < n, Linked m (time k) (time (k+1)) (box k) (box (k+1)) (allowed k) :=
      fun k hk => links k (by omega)
    obtain ⟨X,hd,hX,boxes,windows⟩ := ih prev
    have last := links n (Nat.lt_succ_self n)
    obtain ⟨Y,hdY,hY,hend,window⟩ := linked_step last (boxes n le_rfl)
    have h0 := chain_order prev (Nat.zero_le n) le_rfl
    obtain ⟨Z,hdZ,hl,hr⟩ := glue_steps h0 last.1.le hd hdY hY.symm
    have node (j : ℕ) (hj : j ≤ n) : Z (time j) = X (time j) :=
      hl ⟨chain_order prev (Nat.zero_le j) hj,chain_order prev hj le_rfl⟩
    refine ⟨Z,hdZ,(node 0 (Nat.zero_le n)).trans hX,?_,?_⟩
    · intro j hj
      rcases hj.eq_or_lt with rfl|hlt
      · rw [hr ⟨last.1.le,le_rfl⟩]
        exact hend
      rw [node j (by omega)]
      exact boxes j (by omega)
    intro k hk t ht
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl|hlt
    · rw [hr ht,node _ le_rfl]
      exact window t ht
    have ht' : t ∈ Icc (time 0) (time n) :=
      ⟨(chain_order prev (Nat.zero_le k) hlt.le).trans ht.1,
       ht.2.trans (chain_order prev hlt le_rfl)⟩
    rw [hl ht',node k hlt.le]
    exact windows k hlt t ht

/-- Uniqueness on a compact interval does not require an a priori box
for either solution. Continuity gives a common box after the fact. -/
theorem solves_unique (hX : Solves m a b X) (hY : Solves m a b Y) (h : X a = Y a) :
    EqOn X Y (Icc a b) := by
  have cx : ContinuousOn X (Icc a b) := fun t ht => (hX t ht).continuousWithinAt
  have cy : ContinuousOn Y (Icc a b) := fun t ht => (hY t ht).continuousWithinAt
  obtain ⟨u,hu⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  obtain ⟨v,hv⟩ := isCompact_Icc.exists_bound_of_continuousOn cy
  let B := |u| + |v|
  let w : State := fun _ => B
  let L := 10 + |m| + 4*B
  let S : Set State := {x | ∀ i, |x i| ≤ w i}
  have hb : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hL : 0 ≤ L := by unfold L; positivity
  have rows : RowBounds m w L := by
    constructor <;> simp only [w,L] <;> linarith only [hb,abs_nonneg m]
  have hl : LipschitzOnWith ⟨L,hL⟩ (flow m) S :=
    lipschitzOnWith_iff_norm_sub_le.mpr (fun _ hx _ hy => flow_lip rows hx hy)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => S) (v := fun _ => flow m)
    (fun _ _ => hl) cx
    (fun t ht => (hX t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    ?_ cy
    (fun t ht => (hY t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    ?_ h
  · intro t ht i
    exact (norm_le_pi_norm (X t) i).trans ((hu t ⟨ht.1,ht.2.le⟩).trans
      ((le_abs_self u).trans (le_add_of_nonneg_right (abs_nonneg v))))
  intro t ht i
  exact (norm_le_pi_norm (Y t) i).trans ((hv t ⟨ht.1,ht.2.le⟩).trans
    ((le_abs_self v).trans (le_add_of_nonneg_left (abs_nonneg u))))

theorem solves_prefix (hX : Solves m a b X) (hY : Solves m a c Y)
    (h : X a = Y a) (hcb : c ≤ b) : EqOn X Y (Icc a c) := by
  have hs : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  exact solves_unique (fun t ht => (hX t (hs ht)).mono hs) hY h

/-- Any solution of the ODE with an initial state in the certified box
satisfies every one of the endpoint and interior enclosures. -/
theorem chain_enclosures
    (links : ∀ k < N, Linked m (time k) (time (k+1)) (box k) (box (k+1)) (allowed k))
    (sol : Solves m (time 0) (time N) X) (hx : X (time 0) ∈ box 0) :
    (∀ j ≤ N, X (time j) ∈ box j) ∧
    ∀ k < N, ∀ t ∈ Icc (time k) (time (k+1)), X t ∈ allowed k (X (time k)) t := by
  obtain ⟨Y,hd,hY,nodes,windows⟩ := chain_steps links hx
  have he := solves_unique sol hd hY.symm
  have hnode (j : ℕ) (hj : j ≤ N) : X (time j) = Y (time j) :=
    he ⟨chain_order links (Nat.zero_le j) hj,chain_order links hj le_rfl⟩
  constructor
  · intro j hj
    rw [hnode j hj]
    exact nodes j hj
  intro k hk t ht
  have ht' : t ∈ Icc (time 0) (time N) :=
    ⟨(chain_order links (Nat.zero_le k) hk.le).trans ht.1,
      ht.2.trans (chain_order links hk le_rfl)⟩
  rw [he ht',hnode k hk.le]
  exact windows k hk t ht

#print axioms solves_point
#print axioms solves_congr
#print axioms solves_union
#print axioms glue_steps
#print axioms local_mem
#print axioms local_start
#print axioms local_end
#print axioms unscale_step
#print axioms linked_step
#print axioms chain_order
#print axioms chain_steps
#print axioms solves_unique
#print axioms solves_prefix
#print axioms chain_enclosures

end PC3461.Projection.Middle
