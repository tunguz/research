import ZeroDisk

/- ZERO_WIDE.md §§3–4. Degree-62 polynomial estimates, the entrance
bound and the analytic charts are inputs. All Schwarz costs and radius
reductions below use the larger interval K ≥ (199/200) K₀. -/
open Set MeasureTheory Metric Asymptotics
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Wide

def lower : ℝ := 650133/23529800

variable {K ρ h u w t : ℝ}

theorem deficit (hk : lower ≤ K) : 1-K/seed ≤ 1/200 := by
  unfold lower at hk
  unfold seed
  norm_num
  linarith only [hk]

/-- The projected energy estimate from the logarithmic flux identity. -/
theorem energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f l : Ω → ℝ} (hk : lower ≤ K) (ht : 0 ≤ t) (cap : t ≤ 101/100)
    (iw : Integrable (fun y => W (f y)) μ)
    (is : Integrable (fun y => entropy (f y) (l y)) μ)
    (flux : (∫ y, entropy (f y) (l y) ∂μ) = 75/44*b*h+(1-K/seed)*t) :
    3 * (∫ y, W (f y) ∂μ) ≤ 75/44*b*h+101/20000 := by
  have hw := integral_mono_ae (iw.const_mul 3) is (by
    filter_upwards with y
    dsimp only [W]
    rw [← mul_div_assoc]
    exact pointwise (f y) (l y))
  rw [integral_const_mul] at hw
  linarith only [hw, flux, mul_le_mul_of_nonneg_right (deficit hk) ht, cap]

theorem first (hr : 0 ≤ ρ) (entrance : ρ ≤ 180/1000)
    (mean : h ≤ 165/1000*ρ^2) (moment : u ≤ 3*(68/1000))
    (nw : 0 ≤ w) (cs : b^2*ρ^2 ≤ (1+b*(h+u))*w)
    (en : 3*w ≤ 75/44*b*h+101/20000) : ρ < 142/1000 := by
  have hs := pow_le_pow_left₀ hr entrance 2
  have hh : h ≤ 165/1000*(180/1000)^2 := by linarith only [hs,mean]
  have hm := mul_le_mul_of_nonneg_right (add_le_add hh moment) nw
  unfold b at cs en
  by_contra! bad
  linarith only [hm,cs,en,mean,pow_le_pow_left₀ (by norm_num) bad 2]

theorem second (hr : 0 ≤ ρ) (entrance : ρ ≤ 142/1000)
    (mean : h ≤ 134/1000*ρ^2) (moment : u ≤ 3*(68/1000))
    (nw : 0 ≤ w) (cs : b^2*ρ^2 ≤ (1+b*(h+u))*w)
    (en : 3*w ≤ 75/44*b*h+101/20000) : ρ < 136/1000 := by
  have hs := pow_le_pow_left₀ hr entrance 2
  have hh : h ≤ 134/1000*(142/1000)^2 := by linarith only [hs,mean]
  have hm := mul_le_mul_of_nonneg_right (add_le_add hh moment) nw
  unfold b at cs en
  by_contra! bad
  linarith only [hm,cs,en,mean,pow_le_pow_left₀ (by norm_num) bad 2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Γ P H A : E → ℂ} {x : E} {R L r c z : ℝ}

structure Chart (Γ P : E → ℂ) (R L : ℝ) : Prop where
  analytic : DifferentiableOn ℂ Γ (ball 0 outer)
  polynomial : DifferentiableOn ℂ P (ball 0 outer)
  origin : Γ 0 = P 0
  taylor : (fun y => Γ y - P y) =o[𝓝 0] (fun y => ‖y‖^62)
  size : ∀ y ∈ ball 0 outer, ‖Γ y‖ ≤ R
  cost : ∀ y ∈ ball 0 outer, ‖P y‖ ≤ L

theorem schwarz (a : Chart Γ P R L) (hx : ‖x‖ < outer) :
    ‖Γ x - P x‖ ≤ (R+L) * (‖x‖/outer)^63 := by
  let F := fun y => Γ y - P y
  have hd : DifferentiableOn ℂ F (ball 0 outer) := a.analytic.sub a.polynomial
  have hf : F 0 = 0 := by simp [F,a.origin]
  have hm : MapsTo F (ball 0 outer) (closedBall (F 0) (R+L)) := by
    intro y hy
    rw [mem_closedBall,hf,dist_zero_right]
    exact (norm_sub_le (Γ y) (P y)).trans (add_le_add (a.size y hy) (a.cost y hy))
  have ht : (fun y => F y - F 0) =o[𝓝 0] (fun y => ‖y - 0‖^62) := by
    simp only [hf,sub_zero]
    exact a.taylor
  have hb : x ∈ ball 0 outer := by rwa [mem_ball,dist_zero_right]
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm ht hb
  rw [hf,dist_zero_right,dist_zero_right] at he
  exact he

theorem barrier (a : Chart Γ P R L) (hx : ‖x‖ ≤ r) (small : r < outer)
    (pos : 0 ≤ R+L) (jet : (P x).re ≤ c*‖x‖^2)
    (cost : c + (R+L)/outer^63 * r^61 ≤ z) : (Γ x).re ≤ z*‖x‖^2 := by
  have hr := (Complex.re_le_norm (Γ x-P x)).trans (schwarz a (hx.trans_lt small))
  rw [Complex.sub_re,div_pow,← mul_div_assoc] at hr
  have e : (R+L)*‖x‖^63/outer^63 = (R+L)/outer^63*‖x‖^61*‖x‖^2 := by ring
  rw [e] at hr
  have hn : 0 ≤ (R+L) / outer^63 := by unfold outer; positivity
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 61) hn
  linarith only [jet,hr,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right cost (sq_nonneg ‖x‖)]

/-- Input polynomial bounds, before adding either analytic remainder.
The constants round out the normalized coefficient sums of zero_wide.py. -/
structure Jets (A P : E → ℂ) (x : E) : Prop where
  mean₁ : ‖x‖ ≤ 180/1000 → (A x).re ≤ 141/1000*‖x‖^2
  mean₂ : ‖x‖ ≤ 142/1000 → (A x).re ≤ 133/1000*‖x‖^2
  angular₁ : ‖x‖ ≤ 136/1000 → (P x).re ≤ -285/100*‖x‖^2
  angular₂ : ‖x‖ ≤ 127/1000 → (P x).re ≤ -289/100*‖x‖^2
  angular₃ : ‖x‖ ≤ 120/1000 → (P x).re ≤ -293/100*‖x‖^2

theorem meanCapture (a : Chart H A (165/1000) (45/1000)) (jets : Jets A P x)
    (hx : ‖x‖ ≤ 180/1000) (moment : u ≤ 3*(68/1000))
    (nw : 0 ≤ w) (cs : b^2*‖x‖^2 ≤ (1+b*((H x).re+u))*w)
    (en : 3*w ≤ 75/44*b*(H x).re+101/20000) :
    ‖x‖ < 136/1000 := by
  have h₁ := barrier (z := 165/1000) a hx (by norm_num [outer]) (by norm_num)
    (jets.mean₁ hx) (by norm_num [outer])
  have r₁ := (first (norm_nonneg x) hx h₁ moment nw cs en).le
  have h₂ := barrier (z := 134/1000) a r₁ (by norm_num [outer]) (by norm_num)
    (jets.mean₂ r₁) (by norm_num [outer])
  exact second (norm_nonneg x) r₁ h₂ moment nw cs en

theorem exclude (hk : lower ≤ K) (pos : 0 ≤ z) (pr : 0 ≤ r)
    (price : (1:ℝ)/200 < z*r^2*b^2)
    (bound : (K/seed-1)/b^2 ≤ -z*ρ^2) : ρ < r := by
  rw [div_le_iff₀ (by norm_num [b] : 0 < b^2)] at bound
  by_contra! bad
  have sq := pow_le_pow_left₀ pr bad 2
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq pos) (sq_nonneg b)
  linarith only [ht,deficit hk,price,bound]

theorem annuli (a : Chart Γ P (10^8) 1) (jets : Jets A P x)
    (hx : ‖x‖ ≤ 136/1000) (hk : lower ≤ K)
    (value : (Γ x).re = (K/seed-1)/b^2) : ‖x‖ < 116/1000 := by
  have h₁ := barrier (z := -(245/100)) a hx (by norm_num [outer]) (by norm_num)
    (jets.angular₁ hx) (by norm_num [outer])
  rw [value] at h₁
  have r₁ := (exclude (r := 127/1000) hk (by norm_num) (by norm_num)
    (by norm_num [b]) h₁).le
  have h₂ := barrier (z := -(286/100)) a r₁ (by norm_num [outer]) (by norm_num)
    (jets.angular₂ r₁) (by norm_num [outer])
  rw [value] at h₂
  have r₂ := (exclude (r := 120/1000) hk (by norm_num) (by norm_num)
    (by norm_num [b]) h₂).le
  have h₃ := barrier (z := -(292/100)) a r₂ (by norm_num [outer]) (by norm_num)
    (jets.angular₃ r₂) (by norm_num [outer])
  rw [value] at h₃
  exact exclude hk (by norm_num) (by norm_num) (by norm_num [b]) h₃

theorem capture {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f l : Ω → ℝ} (hk : lower ≤ K) (ht : 0 ≤ t) (cap : t ≤ 101/100)
    (iw : Integrable (fun y => W (f y)) μ)
    (is : Integrable (fun y => entropy (f y) (l y)) μ)
    (flux : (∫ y, entropy (f y) (l y) ∂μ) = 75/44*b*(H x).re+(1-K/seed)*t)
    (hx : ‖x‖ ≤ 180/1000) (moment : u ≤ 3*(68/1000))
    (cs : b^2*‖x‖^2 ≤ (1+b*((H x).re+u))*(∫ y, W (f y) ∂μ))
    (mean : Chart H A (165/1000) (45/1000)) (angular : Chart Γ P (10^8) 1)
    (jets : Jets A P x) (value : (Γ x).re = (K/seed-1)/b^2) : ‖x‖ < 116/1000 := by
  have en := energy hk ht cap iw is flux
  have nw : 0 ≤ ∫ y, W (f y) ∂μ := integral_nonneg fun y => by unfold W; positivity
  exact annuli angular jets (meanCapture mean jets hx moment nw cs en).le hk value

#print axioms deficit
#print axioms energy
#print axioms first
#print axioms second
#print axioms schwarz
#print axioms barrier
#print axioms meanCapture
#print axioms exclude
#print axioms annuli
#print axioms capture
end PC3461.Projection.Zero.Wide
