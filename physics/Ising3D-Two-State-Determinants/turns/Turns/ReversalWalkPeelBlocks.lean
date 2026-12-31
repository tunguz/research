import Turns.ReversalWalkEnumerate

/-!
# Chunked verification of a peeling schedule

A schedule marks some bucket numbers in each pass. The checker records a
bit for each marked bucket hit by a surviving point. Hitting a marked
bucket twice sets an irreversible error bit. Only unmarked points reach
the next pass. The last pass must leave no survivors.

The same schedule and the same bucket tables are used across all chunks.
The composition law below checks the computation in bounded pieces without
postulating that the different chunks have disjoint images.
-/
namespace Turns.Reversal.Packed

abbrev Schedule := List (ℕ × ℕ)

private def hits (h : ℕ → ℕ) (marks seed : ℕ) : List ℕ → ℕ
  | [] => seed
  | x::xs =>
    let a := hits h marks seed xs
    if marks.testBit (h x) then
      if a.testBit (h x + 1) then a ||| 1 else a ||| (1 <<< (h x + 1))
    else a

private theorem hits_keep (h : ℕ → ℕ) (m z x i : ℕ) (xs : List ℕ)
    (hi : (hits h m z xs).testBit i = true) :
    (hits h m z (x::xs)).testBit i = true := by
  rw [hits]
  dsimp only
  split
  · split <;> simp [Nat.testBit_or, hi]
  · exact hi

private theorem hits_marked (h : ℕ → ℕ) (m z : ℕ) {x : ℕ} {xs : List ℕ}
    (hx : x ∈ xs) (hm : m.testBit (h x) = true) :
    (hits h m z xs).testBit (h x + 1) = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hits]
      simp only [hm, ite_true]
      split
      · rename_i hr
        simp [Nat.testBit_or, hr]
      · simp [Nat.testBit_or, Nat.one_shiftLeft]
    · exact hits_keep _ _ _ _ _ _ (ih hmem)

private theorem hits_duplicate (h : ℕ → ℕ) (m z : ℕ) {x y : ℕ} {xs : List ℕ}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) (heq : h x = h y)
    (hm : m.testBit (h x) = true) : (hits h m z xs).testBit 0 = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · contradiction
    · have hy'' : m.testBit (h y) = true := heq ▸ hm
      simp [hits, heq, hy'', hits_marked h m z hy' hy'']
    · simp [hits, ← heq, hm, hits_marked h m z hx' hm]
    · exact hits_keep _ _ _ _ _ _ (ih hx' hy')

private theorem hits_append (h : ℕ → ℕ) (m z : ℕ) (xs ys : List ℕ) :
    hits h m z (xs ++ ys) = hits h m (hits h m z ys) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, hits, ih]

private def unmarked (h : ℕ → ℕ) (m : ℕ) (xs : List ℕ) :=
  xs.filter fun x => !m.testBit (h x)

def audit (hash : ℕ → ℕ → ℕ) : Schedule → List ℕ → List ℕ → List ℕ
  | [], xs, zs => if xs.isEmpty then zs else [1]
  | _::_, _, [] => []
  | (j,m)::p, xs, z::zs =>
    let h := hash (j % 3)
    hits h m z xs :: audit hash p (unmarked h m xs) zs

theorem audit_nil (hash : ℕ → ℕ → ℕ) (p : Schedule) (zs : List ℕ) :
    audit hash p [] zs = zs := by
  induction p generalizing zs with
  | nil => rfl
  | cons a p ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      rcases a with ⟨j,m⟩
      simp [audit, unmarked, hits, ih]

theorem audit_append (hash : ℕ → ℕ → ℕ) (p : Schedule) (xs ys zs : List ℕ) :
    audit hash p (xs ++ ys) zs = audit hash p xs (audit hash p ys zs) := by
  induction p generalizing xs ys zs with
  | nil => cases xs <;> rfl
  | cons a p ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      rcases a with ⟨j,m⟩
      simp only [audit, hits_append, unmarked, List.filter_append, ih]

def clean (zs : List ℕ) : Bool := zs.all fun z => !z.testBit 0

private theorem survivors (hash : ℕ → ℕ → ℕ) (p : Schedule) (xs : List ℕ)
    (hc : clean (audit hash p xs (List.replicate p.length 0)) = true)
    {s : Finset ℕ} (hs : ∀ x ∈ s, x ∈ xs) (hn : s.Nonempty)
    (hbad : ¬ ∃ j : ℕ, j < 3 ∧ ∃ x ∈ s, ∀ y ∈ s, hash j y = hash j x → y = x) : False := by
  induction p generalizing xs with
  | nil =>
    obtain ⟨x,hx⟩ := hn
    cases xs with
    | nil => exact List.not_mem_nil (hs x hx)
    | cons a xs => contradiction
  | cons a p ih =>
    rcases a with ⟨j,m⟩
    simp only [List.length_cons, List.replicate_succ, audit, clean,
      List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
    apply ih _ hc.2
    intro x hx
    refine List.mem_filter.mpr ⟨hs x hx, ?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hm
    refine hbad ⟨j % 3, Nat.mod_lt _ (by decide), x, hx, ?_⟩
    intro y hy heq
    apply Classical.byContradiction
    intro hne
    exact Bool.false_ne_true (hc.1.symm.trans
      (hits_duplicate _ _ _ (hs x hx) (hs y hy) (Ne.symm hne) heq.symm hm))

theorem audit_sound {hash : ℕ → ℕ → ℕ} {p : Schedule} {ds : List ℕ}
    (h : clean (audit hash p ds (List.replicate p.length 0)) = true) :
    ∀ (s : Finset ℕ), s ⊆ ds.toFinset → s.Nonempty →
      ∃ j : ℕ, j < 3 ∧ ∃ x ∈ s, ∀ y ∈ s, hash j y = hash j x → y = x := by
  intro s hs hn
  apply Classical.byContradiction
  exact survivors _ _ _ h (fun _ hmem => List.mem_toFinset.mp (hs hmem)) hn

/-- Reserve the top three digits for splitting a support. Each pair is
the remaining weighted degree and the three-digit prefix, in this order. -/
abbrev Batch := List (ℕ × ℕ)

def cuts : ℕ → ℕ → ℕ → Batch
  | 0,n,z => [(n,z)]
  | k+1,n,z => (List.range (n/2+1)).flatMap fun d =>
    cuts k (n - d*2) (z*32+d)

def expandBatch (b : Batch) : List ℕ :=
  b.flatMap fun a => codesAcc [2,2,1,1] a.1 a.2 []

private theorem codes_tail (ws : List ℕ) (n z : ℕ) (t : List ℕ) :
    codesAcc ws n z t = codesAcc ws n z [] ++ t := by
  induction ws generalizing n z t with
  | nil => rfl
  | cons w ws ih =>
    rw [codesAcc, codesAcc]
    induction List.range (n / w + 1) with
    | nil => rfl
    | cons a l hl =>
      simp only [List.foldr_cons]
      rw [ih, hl, ← List.append_assoc, ← ih]

private theorem cuts_correct (k n z : ℕ) :
    expandBatch (cuts k n z) = codesAcc (List.replicate k 2 ++ [2,2,1,1]) n z [] := by
  induction k generalizing n z with
  | zero => simp [cuts, expandBatch]
  | succ k ih =>
    rw [cuts, List.replicate_succ, List.cons_append, codesAcc]
    induction List.range (n/2+1) with
    | nil => rfl
    | cons a l hl =>
      simp only [List.flatMap_cons, List.foldr_cons]
      rw [codes_tail]
      exact (List.flatMap_append).trans (congrArg₂ List.append (ih _ _) hl)

theorem split_support (n : ℕ) (bs : List Batch) (h : bs.flatten = cuts 3 n 0) :
    support n = bs.flatMap expandBatch := by
  have h₀ (us : List Batch) : us.flatMap expandBatch = expandBatch us.flatten := by
    induction us with
    | nil => rfl
    | cons a us ih =>
      rw [List.flatMap_cons, List.flatten_cons, ih]
      exact List.flatMap_append.symm
  rw [h₀, h, cuts_correct]
  rfl

/-- A successful audit can be assembled from the tables on successive
chunks. Each intermediate table is checked against both neighbors. -/
def chain (hash : ℕ → ℕ → ℕ) (p : Schedule) : List Batch → List ℕ
  | [] => List.replicate p.length 0
  | b::bs => audit hash p (expandBatch b) (chain hash p bs)

theorem chain_check {hash : ℕ → ℕ → ℕ} {p : Schedule} {n : ℕ} (bs : List Batch)
    (h : bs.flatten = cuts 3 n 0) (hc : clean (chain hash p bs) = true) :
    ∀ (s : Finset ℕ), s ⊆ (support n).toFinset → s.Nonempty →
      ∃ j : ℕ, j < 3 ∧ ∃ x ∈ s, ∀ y ∈ s, hash j y = hash j x → y = x := by
  have hf (us : List Batch) :
      audit hash p (us.flatMap expandBatch) (List.replicate p.length 0) = chain hash p us := by
    induction us with
    | nil => rw [List.flatMap_nil, audit_nil, chain]
    | cons a us ih => rw [List.flatMap_cons, audit_append, ih, chain]
  apply audit_sound (p := p)
  rw [split_support _ _ h, hf]
  exact hc

end Turns.Reversal.Packed
