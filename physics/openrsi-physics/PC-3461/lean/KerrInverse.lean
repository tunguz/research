import KerrProfile
import KerrExtract

/- Bidirectional identification with the normalized scalar model.
The Einstein constant of the physical black hole is arbitrary and
negative, regardless of the chosen units in the scalar equations. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Kerr
open Global

namespace Horizon
variable (p : Horizon)
def g (x : ℝ) := -p.Λ*p.G x/p.c
def normP (x : ℝ) := -p.Λ*p.P x/p.c^2
def normQ (x : ℝ) := p.Q x/p.c
def twist := (-p.Λ)^3*p.k^2/p.c^6

theorem model : Model p.twist p.g p.normP p.normQ :=
  NegativeNormalization.normalize p.system p.ads p.pc

theorem normalized (x : ℝ) :
    p.g x = p.ρ/p.L * p.G x := by
  unfold g Λ l c
  field_simp [p.pL.ne',p.pR.ne',p.pw.ne']

theorem affine : ∃ m s, EqOn p.g (Kerr.G m s) I := by
  refine ⟨p.ρ/p.L*p.m,p.ρ/p.L*p.s,fun x _ => ?_⟩
  rw [p.normalized,G,Kerr.G,Kerr.G]
  ring
end Horizon

variable {Λ m s k : ℝ} {g p q : ℝ → ℝ}

theorem inverse (hl : Λ < 0) (h : Range (-1) 1 m s) :
    ∃ k : Horizon, k.Λ = Λ ∧ EqOn k.g (G m s) I := by
  let D := m^2-s^2
  let H := 1-2*m
  let L := D+2*m*H
  have hd : 0 < D := h.pd
  have hh : 0 < H := by unfold H; linarith [h.pc₂]
  have hm := h.pm
  have hl' : 0 < L := by unfold L; positivity
  let u := H*(m-s)/L
  let v := H*(m+s)/L
  have pu : 0 < u := div_pos (mul_pos hh (sub_pos.mpr (abs_lt.mp h.warp).2)) hl'
  have pv : 0 < v := div_pos (mul_pos hh (by linarith [(abs_lt.mp h.warp).1])) hl'
  have gap : 1-(u+v) = D/L := by
    unfold u v
    field_simp
    unfold L
    ring
  have l : 1-(u+v) < u := by
    rw [gap,show u = _ from rfl,div_lt_div_iff_of_pos_right hl']
    have hp : 0 < m-s := sub_pos.mpr (abs_lt.mp h.warp).2
    unfold H D
    nlinarith [mul_pos hp h.right]
  have r : 1-(u+v) < v := by
    rw [gap,show v = _ from rfl,div_lt_div_iff_of_pos_right hl']
    have hp : 0 < m+s := by linarith [(abs_lt.mp h.warp).1]
    unfold H D
    nlinarith [mul_pos hp h.left]
  obtain ⟨k,e,eu,ev⟩ := realize hl pu pv (sub_pos.mp (gap.symm ▸ div_pos hd hl')) l r
  have er : k.ρ = D/L := by rw [Horizon.ρ,Horizon.w,eu,ev,gap]
  have t : k.L = k.ρ*H/L := by
    rw [Horizon.L,Horizon.w,eu,ev,er]
    unfold u v
    field_simp
    unfold D H
    ring
  have sc : k.ρ/k.L = L/H := by
    rw [t]
    field_simp [k.pρ.ne']
  refine ⟨k,e,fun x _ => ?_⟩
  rw [k.normalized,sc,k.warp,eu,ev]
  unfold u v z y G
  field_simp
  ring

def Matches (t : Horizon) (k : ℝ) (g p q : ℝ → ℝ) :=
  k = t.twist ∧ EqOn g t.g I ∧ EqOn p t.normP I ∧ EqOn q t.normQ I

theorem comparison (hl : Λ < 0) (h : Model k g p q) :
    (∃ m s, EqOn g (G m s) I) ↔ ∃ t : Horizon, t.Λ = Λ ∧ Matches t k g p q := by
  constructor
  · rintro ⟨m,s,hg⟩
    obtain ⟨hr,hp,hq,hk⟩ := extract (by norm_num) h hg
    obtain ⟨t,e,ht⟩ := inverse hl hr
    obtain ⟨_,hp',hq',hk'⟩ := extract (by norm_num) t.model ht
    exact ⟨t,e,hk.trans hk'.symm,hg.trans ht.symm,hp.trans hp'.symm,hq.trans hq'.symm⟩
  rintro ⟨t,_,_,eg,_⟩
  obtain ⟨m,s,e⟩ := t.affine
  exact ⟨m,s,eg.trans e⟩

#print axioms Horizon.model
#print axioms inverse
#print axioms comparison
end PC3461.Kerr
end
