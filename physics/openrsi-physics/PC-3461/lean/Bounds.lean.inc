/- Exact rational arithmetic from the reconstruction in COUNTEREXAMPLE.md.
   Here g, a, b are G, G', G'' and q, r are Q, Q'. -/
private theorem absProduct {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

theorem reconstructBounds {g a b q r : ℝ}
    (hg : 0.21 < g ∧ g < 0.22) (ha : |a| < 0.000017) (hb : |b| < 0.000034)
    (hq : |q| ≤ 0.4) (hr : |r| < 0.72) :
    let p := 2*g*(1-g)+r*a+q*(b-a^2/g)
    0.32 < p ∧ p < 0.35 := by
  have hg0 : 0 < g := by linarith [hg.1]
  have hsq : |a^2| ≤ 0.000017 * 0.000017 := by
    rw [sq]
    exact absProduct ha.le ha.le
  have hfrac : |a^2/g| ≤ 0.000001 := by
    rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    linarith [hg.1]
  have ht : |b-a^2/g| ≤ 0.000035 := by
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp hb, abs_le.mp hfrac]
  have hqerr := abs_le.mp (absProduct hq ht)
  have hrerr := abs_le.mp (absProduct hr.le ha.le)
  have hlow := mul_le_mul hg.1.le (show (0.78 : ℝ) ≤ 1 - g by linarith [hg.2])
    (by norm_num) hg0.le
  have hupp := mul_le_mul hg.2.le (show 1 - g ≤ (0.79 : ℝ) by linarith [hg.1])
    (by linarith [hg.2]) (by norm_num)
  dsimp
  constructor <;> linarith

theorem kBound {g a b r p : ℝ}
    (hg : 0.21 < g ∧ g < 0.22) (ha : |a| < 0.000017) (hb : |b| < 0.000034)
    (hr : |r| < 0.72) (hp : 0.32 < p ∧ p < 0.35) :
    0.02 < p*r*(2*g^2*a+2*r*b*g-r*a^2)-2*g^2*p^2+p^3 := by
  have pg : 0 < g := by linarith [hg.1]
  have pp : 0 < p := by linarith [hp.1]
  have hga : |g| ≤ 0.22 := by rw [abs_of_pos pg]; exact hg.2.le
  have hpa : |p| ≤ 0.35 := by rw [abs_of_pos pp]; exact hp.2.le
  have htwo : |(2 : ℝ)| ≤ 2 := by norm_num
  have hsqg : |g^2| ≤ 0.22 * 0.22 := by rw [sq]; exact absProduct hga hga
  have hsqa : |a^2| ≤ 0.000017 * 0.000017 := by rw [sq]; exact absProduct ha.le ha.le
  have err1 := abs_le.mp (absProduct (absProduct htwo hsqg) ha.le)
  have err2 := abs_le.mp (absProduct (absProduct (absProduct htwo hr.le) hb.le) hga)
  have err3 := abs_le.mp (absProduct hr.le hsqa)
  have hdelta : |2*g^2*a+2*r*b*g-r*a^2| ≤ 0.001 := by
    rw [abs_le]
    constructor <;> linarith
  have herr := abs_le.mp (absProduct (absProduct hpa hr.le) hdelta)
  have hpos : 0.22 ≤ p - 2*g^2 := by linarith [hp.1, (abs_le.mp hsqg).2]
  have hp2 : 0.32 * 0.32 ≤ p^2 := by
    rw [sq]
    exact mul_le_mul hp.1.le hp.1.le (by norm_num) pp.le
  have hmain := mul_le_mul hp2 hpos (by norm_num) (sq_nonneg p)
  linarith

#print axioms reconstructBounds
#print axioms kBound
