import SturmHomogeneous

/- The regular interior jets of the warp function in the six state
variables of a single shot. The launch may have any positive inward
slope and need not close to a second axis. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def A (z : S) := z.1.1*z.2.1/z.1.2.2.2
def B (z : S) := (z.1.2.1-2*z.1.1+2*z.1.1^2 + A z*(z.2.1-z.1.2.2.1))/z.1.2.2.2
def W (z : S) := (z.1.2.1*z.2.2/z.1.2.2.2 + A z*(z.1.2.1/z.1.1-2) +
    B z*(z.2.1-2*z.1.2.2.1))/(z.1.2.2.2*z.1.1)

variable {w : ℝ → S} {t K : ℝ}

theorem A_flow (d : Flow K w t) : HasDerivAt (G w) (A (w t)) t := d₁ (d₁ d.2)

theorem B_flow (d : Flow K w t) : HasDerivAt (A ∘ w) (B (w t)) t := by
  have g := d₁ (d₁ d.2)
  have u := d₁ (d₂ d.2)
  have q := d₂ (d₂ (d₂ (d₁ d.2)))
  obtain ⟨pg,_,pq⟩ := d.1
  refine ((g.fun_mul u).fun_div q pq.ne').congr_deriv ?_
  simp only [vector,B,A]
  field_simp
  ring

theorem W_flow (d : Flow K w t) : HasDerivAt (B ∘ w) ((w t).1.1*W (w t)) t := by
  have g := A_flow d
  have p := d₁ (d₂ (d₁ d.2))
  have u := d₁ (d₂ d.2)
  have r := d₁ (d₂ (d₂ (d₁ d.2)))
  have q := d₂ (d₂ (d₂ (d₁ d.2)))
  have l := (p.fun_sub (g.const_mul 2)).fun_add ((g.fun_pow 2).const_mul 2)
  have e := (B_flow d).fun_mul (u.fun_sub r)
  obtain ⟨pg,_,pq⟩ := d.1
  refine ((l.fun_add e).fun_div q pq.ne').congr_deriv ?_
  simp only [Function.comp_apply,G,vector,W,B,A]
  field_simp
  ring

private theorem constraint {g p q r u v K : ℝ} (hg : 0<g) (hp : 0<p) (hq : 0<q)
    (e : r*(2*u+v)-(u^2+u*v+v^2)-q*(6*g+p/g-4+K/(g*p^2))=0) :
    p*v/q*v/q + p*(K/(g*p^2)-p/g+2*g)/q - p*v*r/q^2 +
      (g*u/q)*((p*v/q*g-p*(g*u/q))/g^2) =
      -(2*p/g)*((p-2*g+2*g^2 + g*u/q*(u-r))/q) := by
  linear_combination (norm := (field_simp; ring)) -(p/q^2)*e

theorem balance_flow (d : Flow K w t) (e : energy K (w t)=0) :
    HasDerivAt (W ∘ w) ((-10*B (w t)-3*(w t).1.2.2.1*W (w t))/(w t).1.2.2.2) t := by
  have g := A_flow d
  have p := d₁ (d₂ (d₁ d.2))
  have u := d₁ (d₂ d.2)
  have v := d₂ (d₂ d.2)
  have r := d₁ (d₂ (d₂ (d₁ d.2)))
  have q := d₂ (d₂ (d₂ (d₁ d.2)))
  obtain ⟨pg,pp,pq⟩ := d.1
  have l := ((p.fun_mul v).fun_div q pq.ne').fun_add
    ((B_flow d).fun_mul ((p.fun_div g pg.ne').sub_const 2))
  have m := (W_flow d).fun_mul (u.fun_sub (r.const_mul 2))
  refine ((l.fun_add m).fun_div (q.fun_mul g) (mul_pos pq pg).ne').congr_deriv ?_
  have c := constraint (K:=K) (u:=(w t).2.1) (v:=(w t).2.2) (r:=(w t).1.2.2.1) pg pp pq e
  simp only [Function.comp_apply,G,vector,W,B,A]
  linear_combination (norm := (field_simp; ring)) c/((w t).1.2.2.2*(w t).1.1)

theorem jet_flow (d : ∀ᶠ x in 𝓝 t, Flow K w x) :
    deriv (G w) t=A (w t) ∧ deriv (deriv (G w)) t=B (w t) ∧
      deriv (deriv (deriv (G w))) t=(w t).1.1*W (w t) := by
  have i : deriv (G w) =ᶠ[𝓝 t] A ∘ w := d.mono fun _ h => (A_flow h).deriv
  have j : deriv (deriv (G w)) =ᶠ[𝓝 t] B ∘ w := by
    filter_upwards [d,i.eventuallyEq_nhds] with x f k
    exact k.deriv_eq.trans (B_flow f).deriv
  exact ⟨i.self_of_nhds,j.self_of_nhds,j.deriv_eq.trans (W_flow d.self_of_nhds).deriv⟩

#print axioms jet_flow
#print axioms balance_flow
end PC3461.Bifurcation
end
