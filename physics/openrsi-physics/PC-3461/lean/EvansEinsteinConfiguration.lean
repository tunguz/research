import EvansEinsteinRadial

/-! Configuration block. The supplied intrinsic Ricci tensor and its
angular variation are explicit functions of the coframe amplitudes.
Their derivation by angular projection is separate from this proof. -/

open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 10000
namespace PC3461.Evans.Einstein

def angular (d b c z : ℝ) (q : Components) : Components :=
  ![12*q 0 - 24*q 2*z - 4*q 7*z^2 - c*q 4*z^2/2,
    2*(b*q 1 - 12*b*q 3 + 6*q 1 - 6*q 5*z),
    -z*(q 6 + 2*q 7 + 4*q 8 + c*q 4/2),
    -q 1 + 12*q 3 + q 5*z - 4*q 9*z,
    -16*b^2*q 7 + 4*b*q 4 - 48*b*q 6 + 12*q 4 + d*q 4*z^2/2,
    2*b*q 5 + d*(2*b*q 3*z - q 1*z + q 5*z^2)/2,
    2*b*q 6 + 4*b*q 7 - 3*q 4/2 + 12*q 6 + d*(b*q 0 - 2*b*q 2*z + q 6*z^2)/2,
    2*b*q 7 - q 4/2 + 12*q 6 + 12*q 7 + 24*q 8 + 3*c*q 4/2
      + d*(-3*q 0 + 6*q 2*z + q 7*z^2)/2,
    -2*b*q 8 + 4*q 8 - c*q 4/2 + d*(q 0 - 2*q 2*z + q 8*z^2)/2,
    -2*b*q 9 + 4*q 9 + d*(-2*q 3*z + q 9*z^2)/2]

def background (y : ℝ) : M :=
  let b := Z y/(5*(X y)^2)
  (5/X y) • diagonal ![0,2*b^2,1-b/2,1-b/2]

def intrinsic (y w : ℝ) (q : Components) : M :=
  (5/X y) • mat (angular (19*Z y/(70*X y*A y)) (Z y/(5*(X y)^2))
    (5*(X y)^2/Z y) (w*X y/(5*y)) q)

def configurationTable (y w : ℝ) (q : Components) : Components :=
  ![((11718750*y^7 - 575390625*y^6 - 1155218750*y^5 + 158392500*y^4 - 37267293000*y^3 - 112201611200*y^2 - 123721032960*y - 257239067904)/(6*(X y)^2*(A y)^2*(Z y)^2))*q 0 +
    (-192080*(X y)*(125*y^2 + 1680*y + 1176)/(Z y)^3)*q 1 +
    (-8*w*(X y)/(y*(A y)))*q 2 +
    (-(X y)*(4638671875*w^2*y^9 + 58447265625*w^2*y^8 + 430951171875*w^2*y^7 + 2084930859375*w^2*y^6 + 7283358468750*w^2*y^5 + 18501355687500*w^2*y^4 + 33916677263000*w^2*y^3 + 42698398629600*w^2*y^2 + 32175890893440*w^2*y + 10599117000192*w^2 - 37597656250*y^9 - 511328125000*y^8 - 3180406250000*y^7 - 4273780000000*y^6 + 46410129500000*y^5 + 182409732400000*y^4 + 244578153120000*y^3 + 141833869632000*y^2)/(114*y^2*(A y)*(Z y)^4))*q 4 +
    (1400*(X y)/(19*(Z y)))*q 6 +
    (-4*(296875*w^2*y^5 + 2078125*w^2*y^4 + 8029875*w^2*y^3 + 17432975*w^2*y^2 + 18703790*w^2*y + 7663992*w^2 - 1093750*y^5 - 8750000*y^4 - 19698000*y^3 - 19619600*y^2)/(285*y^2*(X y)*(A y)*(Z y)))*q 7 +
    (5600*(X y)/(19*(Z y)))*q 8,
   (-30324*y*(5*y + 14)*(25*y - 98)/((X y)^2*(A y)^2*(Z y)))*q 0 +
    (5*(115*y^2 + 238*y + 294)/((X y)^2*(A y)))*q 1 +
    (-12*(Z y)/((X y)^2*(A y)))*q 3 +
    (-164228400*y*(X y)/(Z y)^3)*q 4 +
    (-6*w*(X y)/(y*(A y)))*q 5,
   (-12*(5*y + 14)*(125*y^2 + 350*y - 686)/((X y)*(A y)*(Z y)))*q 2 +
    (-5*w*(X y)^3/(4*y*(A y)*(Z y)))*q 4 +
    (-109485600*y*(X y)/(Z y)^3)*q 5 +
    (-w*(X y)/(2*y*(A y)))*q 6 +
    (-w*(X y)/(y*(A y)))*q 7 +
    (-2*w*(X y)/(y*(A y)))*q 8,
   (-5/(2*(A y)))*q 1 +
    (6*(1875*y^3 + 6125*y^2 + 38710*y + 60368)/((X y)*(A y)*(Z y)))*q 3 +
    (w*(X y)/(2*y*(A y)))*q 5 +
    (-109485600*y*(X y)/(Z y)^3)*q 6 +
    (-2*w*(X y)/(y*(A y)))*q 9,
   (19*(1171875*y^6 + 9843750*y^5 + 40853750*y^4 - 60162200*y^3 - 526203160*y^2 - 968083200*y - 440477856)/(105*(X y)^5*(A y)^2))*q 0 +
    (-7448*(125*y^2 + 1680*y + 1176)/((X y)^2*(A y)*(Z y)))*q 1 +
    (-38*w*(Z y)^2/(175*y*(X y)^2*(A y)^2))*q 2 +
    ((4638671875*w^2*y^9 + 58447265625*w^2*y^8 + 430951171875*w^2*y^7 + 2084930859375*w^2*y^6 + 7283358468750*w^2*y^5 + 18501355687500*w^2*y^4 + 33916677263000*w^2*y^3 + 42698398629600*w^2*y^2 + 32175890893440*w^2*y + 10599117000192*w^2 + 105957031250*y^9 + 1441015625000*y^8 + 9754445312500*y^7 + 25035484250000*y^6 - 47155760050000*y^5 - 237944094080000*y^4 - 178517769024000*y^3 + 60433561843200*y^2)/(2100*y^2*(X y)^2*(A y)^2*(Z y)^2))*q 4 +
    (-28*(Z y)/((X y)^2*(A y)))*q 6 +
    (-(Z y)*(296875*w^2*y^5 + 2078125*w^2*y^4 + 8029875*w^2*y^3 + 17432975*w^2*y^2 + 18703790*w^2*y + 7663992*w^2 + 4812500*y^5 + 38500000*y^4 + 102312000*y^3 + 167658400*y^2)/(2625*y^2*(X y)^4*(A y)^2))*q 7 +
    (-16*(Z y)/((X y)^2*(A y)))*q 8,
   (-19*w*(Z y)/(280*y*(A y)^2))*q 1 +
    (-22344/(5*(X y)^2*(A y)))*q 2 +
    (19*w*(Z y)^2/(700*y*(X y)^2*(A y)^2))*q 3 +
    (19*(244140625*w^2*y^9 + 3076171875*w^2*y^8 + 22681640625*w^2*y^7 + 109733203125*w^2*y^6 + 383334656250*w^2*y^5 + 973755562500*w^2*y^4 + 1785088277000*w^2*y^3 + 2247284138400*w^2*y^2 + 1693467941760*w^2*y + 557848263168*w^2 + 10718750000*y^7 - 229981500000*y^6 - 2652144600000*y^5 - 7533569680000*y^4 - 7634949504000*y^3)/(1400*y^2*(X y)^2*(A y)^2*(Z y)^2))*q 5,
   (19*(Z y)^2/(280*(X y)^3*(A y)^2))*q 0 +
    (-19*w*(Z y)^2/(700*y*(X y)^2*(A y)^2))*q 2 +
    (-22344/(5*(X y)^2*(A y)))*q 3 +
    (-15/(4*(A y)))*q 4 +
    ((4638671875*w^2*y^9 + 58447265625*w^2*y^8 + 430951171875*w^2*y^7 + 2084930859375*w^2*y^6 + 7283358468750*w^2*y^5 + 18501355687500*w^2*y^4 + 33916677263000*w^2*y^3 + 42698398629600*w^2*y^2 + 32175890893440*w^2*y + 10599117000192*w^2 + 82031250000*y^9 + 1115625000000*y^8 + 7420437500000*y^7 + 25870089000000*y^6 + 32249271600000*y^5 + 8629386080000*y^4 + 18929253504000*y^3 + 74000279808000*y^2)/(1400*y^2*(X y)^2*(A y)^2*(Z y)^2))*q 6 +
    (2*(Z y)/((X y)^2*(A y)))*q 7,
   (-19*(46875*y^4 + 262500*y^3 + 458150*y^2 - 528220*y - 230496)/(840*(X y)^3*(A y)^2))*q 0 +
    (1862*(125*y^2 + 1680*y + 1176)/((A y)*(Z y)^2))*q 1 +
    (19*w*(Z y)/(140*y*(A y)^2))*q 2 +
    (-(4638671875*w^2*y^9 + 58447265625*w^2*y^8 + 430951171875*w^2*y^7 + 2084930859375*w^2*y^6 + 7283358468750*w^2*y^5 + 18501355687500*w^2*y^4 + 33916677263000*w^2*y^3 + 42698398629600*w^2*y^2 + 32175890893440*w^2*y + 10599117000192*w^2 - 6835937500*y^9 - 92968750000*y^8 - 245000000000*y^7 - 5240011000000*y^6 - 48758067400000*y^5 - 126566121920000*y^4 - 103365470208000*y^3 + 64133575833600*y^2)/(3360*y^2*(A y)^2*(Z y)^3))*q 4 +
    (25/(A y))*q 6 +
    ((296875*w^2*y^5 + 2078125*w^2*y^4 + 8029875*w^2*y^3 + 17432975*w^2*y^2 + 18703790*w^2*y + 7663992*w^2 + 11375000*y^5 + 91000000*y^4 + 220500000*y^3 + 285376000*y^2)/(4200*y^2*(X y)^2*(A y)^2))*q 7 +
    (40/(A y))*q 8,
   (19*(Z y)/(56*(X y)*(A y)^2))*q 0 +
    (-19*w*(Z y)/(140*y*(A y)^2))*q 2 +
    (-25*(X y)^2/(4*(A y)*(Z y)))*q 4 +
    (19*w^2*(X y)*(Z y)/(1400*y^2*(A y)^2))*q 8,
   (-19*w*(Z y)/(140*y*(A y)^2))*q 3 +
    (19*w^2*(X y)*(Z y)/(1400*y^2*(A y)^2))*q 9]

theorem configuration_table {y : ℝ} (hy : 0 < y) (w : ℝ) (q : Components) :
    configuration y (background y) (mat q) (intrinsic y w q) = configurationTable y w q := by
  obtain ⟨hx,ha,_,hX,hA,hZ,hn⟩ := positive hy
  simp only [configuration, evolution, mixed_eq hy, metric_form hy, log_factor hy, ham, deltaU]
  funext i
  fin_cases i <;>
    norm_num [read, configurationTable, U, dot, inverse, mat, move, W, I, intrinsic,
      background, angular, curvature, moveDot, Wdot, e, Matrix.single_apply, lapse, Matrix.vecHead, Matrix.vecTail,
      Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  all_goals
    field_simp
    simp only [x, a, X, A, Z]
    ring

/-- Both projected coefficient blocks as explicit rational functions
of the radius and frequency, assuming the projected intrinsic Ricci data. -/
theorem full_table {y : ℝ} (hy : 0 < y) (w : ℝ) (q p u : Components)
    (h : mat u + curvature y (mat q) + (2:ℝ) • move y (mat p) =
      evolution (lapse y) (ell y) (metric y 1) (inverse y) (dot y) (background y)
        (mat q) (mat p + move y (mat q)) (intrinsic y w q)) :
    u = configurationTable y w q + velocityTable y p := by
  rw [radial_equation hy _ _ _ p u h, configuration_table hy]

#print axioms configuration_table
#print axioms full_table
end PC3461.Evans.Einstein
