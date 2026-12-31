import Turns.ReversalMixedJet
import Turns.ReversalMixedBranches

/-!
# Branch selection without a global implicit power series

It suffices to exhibit polynomial approximations of the three principal
equations at each precision. The first two use fixed-point coordinates
after normalization by the Jacobian. The third carries the scale ρ.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial

variable {R k : Type*} [CommRing R] [Field k] {φ : R →+* k}

/-- All three inputs are centered at the closed point. -/
structure Point (s : System R) (I : Ideal R) (ρ a b z : R) : Prop where
  p : value (atZ s.f z) a b - a ∈ I
  q : value (atZ s.g z) a b - b ∈ I
  h : ρ * value (atZ s.h z) a b ∈ I

lemma zero_derivatives (f : Tri R) {z : R}
    (hz : φ z = 0) (h : φ ((dx f).coeff 0) = 0 ∧ φ ((dy f).coeff 0) = 0) :
    φ (dx (atZ f z)) = 0 ∧ φ (dy (atZ f z)) = 0 := by
  simp only [dx,dy,atZ,coeff_map,coe_mapRingHom,coe_evalRingHom,
    eval_res φ _ hz] at h ⊢
  exact h

variable {s : System R} {I : Ideal R} {ρ a b z : R}

theorem Point.evaluations (hr : Regular φ s)
    (hfg : I.FG) (ht : ∀ x, φ x = 0 → x ∈ I.radical) (h : Point s I ρ a b z)
    (ha : φ a = 0) (hb : φ b = 0) (hz : φ z = 0) :
    ∃ N : ℕ, ∀ n ≥ N, (run s n).1.eval z-a ∈ I ∧ (run s n).2.eval z-b ∈ I ∧
      ρ*(out s n).eval z ∈ I := by
  obtain ⟨N,hN⟩ := converge φ I hfg ht (atZ s.f z) (atZ s.g z) ha hb
    (zero_derivatives _ hz hr.df) (zero_derivatives _ hz hr.dg) h.p h.q
    (fun n => (run s n).1.eval z) (fun n => (run s n).2.eval z)
    (by simp [run,seed,hz,map_ofNat]) (by simp [run])
    (fun n => atZ_value ..) (fun n => atZ_value ..)
  refine ⟨N,fun n hn => ⟨(hN n hn).1,(hN n hn).2,?_⟩⟩
  obtain ⟨hx,hy⟩ := hN n hn
  have hc := I.mul_mem_left ρ (value_congr I (atZ s.h z) hx hy)
  rw [mul_sub] at hc
  rw [out,atZ_value]
  exact (I.sub_mem_iff_left h.h).mp hc

/-- The sequence of polynomials can change with each precision.
The three points must solve the same system at each precision. -/
def Input (φ : R →+* k) (I : Ideal R) (u ρ P Q B : R) : Prop :=
  ∀ n : ℕ, ∃ s : System R, Regular φ s ∧ Point s (I^n) ρ (Q-1) (P-2) (B-1) ∧
    ∀ j p q b, Candidate j u ρ p q b → Point s (I^n) ρ (q-1) (p-2) (b-1)

variable {u P Q B : R}

theorem Point.same (hr : Regular φ s)
    (hfg : I.FG) (ht : ∀ x, φ x = 0 → x ∈ I.radical)
    (h : Point s I ρ a b z) (ha : φ a = 0) (hb : φ b = 0) (hz : φ z = 0)
    (g : Point s I ρ P Q z) (hp : φ P = 0) (hq : φ Q = 0) :
    a-P ∈ I ∧ b-Q ∈ I := by
  obtain ⟨N,hN⟩ := h.evaluations hr hfg ht ha hb hz
  obtain ⟨M,hM⟩ := g.evaluations hr hfg ht hp hq hz
  obtain ⟨e₁,e₂,_⟩ := hN (N+M) (by omega)
  obtain ⟨d₁,d₂,_⟩ := hM (N+M) (by omega)
  exact ⟨by simpa using I.sub_mem d₁ e₁, by simpa using I.sub_mem d₂ e₂⟩

variable [CharP k 3]

theorem Point.product (units : ∀ x, φ x ≠ 0 → IsUnit x) (hr : Regular φ s)
    (hfg : I.FG) (ht : ∀ x, φ x = 0 → x ∈ I.radical)
    (h : Point s I ρ a b z) (ha : φ a = 0) (hb : φ b = 0) (hz : φ z = 0)
    {a₀ b₀ z₀ a₁ b₁ z₁ : R}
    (h₀ : Point s I ρ a₀ b₀ z₀) (ha₀ : φ a₀ = 0) (hb₀ : φ b₀ = 0) (hz₀ : φ z₀ = 0)
    (h₁ : Point s I ρ a₁ b₁ z₁) (ha₁ : φ a₁ = 0) (hb₁ : φ b₁ = 0) (hz₁ : φ z₁ = 0) :
    ρ*((z₁-z₀)*(z-z₀)*(z-z₁)) ∈ I := by
  obtain ⟨N,hN⟩ := h.evaluations hr hfg ht ha hb hz
  obtain ⟨N₀,hN₀⟩ := h₀.evaluations hr hfg ht ha₀ hb₀ hz₀
  obtain ⟨N₁,hN₁⟩ := h₁.evaluations hr hfg ht ha₁ hb₁ hz₁
  let n := N+N₀+N₁
  exact vdM φ units (divideIdeal ρ I) z₀ z₁ z hz₀ hz₁ hz (out s n) (hr.second n)
    (hN₀ n (by unfold n; omega)).2.2 (hN₁ n (by unfold n; omega)).2.2
    (hN n (by unfold n; omega)).2.2

lemma centered {j : Bool} (h : Candidate j u ρ P Q B) (hu : φ u = 1) (hr : φ ρ = 0) :
    φ (Q-1) = 0 ∧ φ (P-2) = 0 ∧ φ (B-1) = 0 := by
  obtain ⟨hp,hq,hb⟩ := h.residues φ hu hr
  simp [hp,hq,hb,map_ofNat]

theorem Input.force [IsDomain R] [CharZero R] [IsHausdorff I R]
    (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (hfg : ∀ n : ℕ, (I^n).FG) (ht : ∀ n : ℕ, ∀ x, φ x = 0 → x ∈ (I^n).radical)
    {E : R} (hu : φ u = 1) (he : 2*E = u*(u-1))
    (hr : φ ρ = 0) (hn : ρ ≠ 0) (hp : φ P = 2) (hq : φ Q = 1)
    (hb : φ B = 1) (h : Input φ I u ρ P Q B) :
    ∃ j, Branch j u ρ (E*P) (E*Q) B := by
  obtain ⟨p₀,q₀,b₀,h₀⟩ := candidate_exists φ units false hu ρ
  obtain ⟨p₁,q₁,b₁,h₁⟩ := candidate_exists φ units true hu ρ
  obtain ⟨e₀,f₀,g₀⟩ := centered h₀ hu hr
  obtain ⟨e₁,f₁,g₁⟩ := centered h₁ hu hr
  have e : φ (P-2) = 0 := by rw [map_sub,hp,map_ofNat,sub_self]
  have f : φ (Q-1) = 0 := by rw [map_sub,hq,map_one,sub_self]
  have g : φ (B-1) = 0 := by rw [map_sub,hb,map_one,sub_self]
  have hv : ρ*(((b₁-1)-(b₀-1))*((B-1)-(b₀-1))*((B-1)-(b₁-1))) = 0 := by
    apply separated (I := I)
    intro n
    obtain ⟨s,reg,pt,cand⟩ := h n
    exact pt.product units reg (hfg n) (ht n) f e g (cand _ _ _ _ h₀) e₀ f₀ g₀
      (cand _ _ _ _ h₁) e₁ f₁ g₁
  have hd := separated_candidates φ hu h₀ h₁
  have hb' : B-1 = b₀-1 ∨ B-1 = b₁-1 := by
    simpa only [mul_eq_zero,hn,sub_eq_zero,hd,false_or] using hv
  obtain ⟨j,p,q,hc⟩ : ∃ (j : Bool) (p q : R), Candidate j u ρ p q B := by
    rcases hb' with eq|eq
    · rw [sub_left_inj.mp eq]; exact ⟨false,p₀,q₀,h₀⟩
    · rw [sub_left_inj.mp eq]; exact ⟨true,p₁,q₁,h₁⟩
  obtain ⟨e',f',_⟩ := centered hc hu hr
  have hsame (n : ℕ) : Q-1-(q-1) ∈ I^n ∧ P-2-(p-2) ∈ I^n := by
    obtain ⟨s,reg,pt,cand⟩ := h n
    exact pt.same reg (hfg n) (ht n) f e g (cand _ _ _ _ hc) e' f'
  have p' := separated (I := I) fun n => (hsame n).1
  have q' := separated (I := I) fun n => (hsame n).2
  rw [sub_left_inj.mp (sub_eq_zero.mp p'),sub_left_inj.mp (sub_eq_zero.mp q')]
  exact ⟨j,hc.realize he⟩

end Turns.ReversalMixed.Implicit
