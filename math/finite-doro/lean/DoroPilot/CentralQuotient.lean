import DoroPilot.ConjugatePairs

/-!
# The quotient of a Moufang loop by a central element

The quotient consists of the orbits of powers of left translation by the central element.
The action is free, the multiplication descends, and the quotient is again a Moufang loop.
-/

noncomputable section

namespace Doro

variable {L : Type*} [MoufangLoop L]

/-- A central element with its two defining properties. -/
abbrev CentralElement (L : Type*) [MoufangLoop L] := {z : L // z ∈ commutant L ∩ nucleus L}

namespace CentralElement

variable (z : CentralElement L)

private abbrev T := Subgroup.zpowers (Lperm z.val)

private theorem slide (f : z.T) (x y : L) :
    f.val (x * y) = f.val x * y ∧ f.val (x * y) = x * f.val y := by
  obtain ⟨n, hn⟩ := f.property
  have hR : Commute (Lperm z.val) (Rperm y) := Equiv.Perm.ext fun w =>
    ((z.property.2 w y).1).symm
  have hL : Commute (Lperm z.val) (Lperm x) := Equiv.Perm.ext fun w => by
    change z.val * (x * w) = x * (z.val * w)
    rw [← (z.property.2 x w).1, z.property.1 x, (z.property.2 x w).2.1]
  rw [← hn]
  exact ⟨congrArg (fun g : Equiv.Perm L => g x) (hR.zpow_left n).eq,
    congrArg (fun g : Equiv.Perm L => g y) (hL.zpow_left n).eq⟩

/-- The orbit set of the cyclic group of central translations. -/
def Factor := Quotient (MulAction.orbitRel z.T L)

/-- The quotient map. -/
def proj (x : L) : z.Factor := Quotient.mk _ x

theorem proj_surjective : Function.Surjective z.proj := Quotient.mk_surjective

private theorem proj_eq {x y : L} :
    z.proj x = z.proj y ↔ ∃ f : z.T, f.val y = x := Quotient.eq

private instance : Mul z.Factor where
  mul := Quotient.lift₂ (fun x y => z.proj (x * y)) (by
    rintro a b x y ⟨f, rfl⟩ ⟨g, rfl⟩
    apply z.proj_eq.mpr
    refine ⟨f * g, ?_⟩
    change f.val (g.val (x * y)) = f.val x * g.val y
    rw [(z.slide g x y).2, (z.slide f x (g.val y)).1])

theorem proj_mul (x y : L) : z.proj (x * y) = z.proj x * z.proj y := rfl

instance : MoufangLoop z.Factor where
  one := z.proj 1
  mul := (· * ·)
  one_mul := by rintro ⟨x⟩; exact congrArg z.proj (Loop.one_mul x)
  mul_one := by rintro ⟨x⟩; exact congrArg z.proj (Loop.mul_one x)
  left_bij := by
    rintro ⟨a⟩
    constructor
    · rintro ⟨x⟩ ⟨y⟩ he
      obtain ⟨f, hf⟩ := z.proj_eq.mp he
      exact z.proj_eq.mpr ⟨f, Loop.mul_left_cancel ((z.slide f a y).2.symm.trans hf)⟩
    · rintro ⟨x⟩
      obtain ⟨y, hy⟩ := (Loop.left_bij a).surjective x
      exact ⟨z.proj y, congrArg z.proj hy⟩
  right_bij := by
    rintro ⟨a⟩
    constructor
    · rintro ⟨x⟩ ⟨y⟩ he
      obtain ⟨f, hf⟩ := z.proj_eq.mp he
      exact z.proj_eq.mpr ⟨f, Loop.mul_right_cancel ((z.slide f y a).1.symm.trans hf)⟩
    · rintro ⟨x⟩
      obtain ⟨y, hy⟩ := (Loop.right_bij a).surjective x
      exact ⟨z.proj y, congrArg z.proj hy⟩
  moufang := by rintro ⟨x⟩ ⟨y⟩ ⟨w⟩; exact congrArg z.proj (MoufangLoop.moufang x y w)

theorem proj_one : z.proj 1 = 1 := rfl

theorem proj_self : z.proj z.val = 1 := by
  exact z.proj_eq.mpr ⟨⟨Lperm z.val, Subgroup.mem_zpowers _⟩, Loop.mul_one _⟩

instance [Finite L] : Finite z.Factor := Finite.of_surjective _ z.proj_surjective

/-- Every orbit is a free copy of the same cyclic translation group. -/
theorem card_eq [Finite L] : Nat.card L = Nat.card z.Factor * orderOf (Lperm z.val) := by
  classical
  let f (p : z.Factor × z.T) : L := p.2.val (Quotient.out p.1)
  have proj_f (q : z.Factor) (g : z.T) : z.proj (f (q, g)) = q :=
    (z.proj_eq.mpr ⟨g, rfl⟩).trans (Quotient.out_eq q)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨q, g⟩ ⟨r, h⟩ eqv
      have eqr := (proj_f q g).symm.trans ((congrArg z.proj eqv).trans (proj_f r h))
      subst r
      have trans (a : z.T) (x : L) : a.val x = a.val 1 * x := by
        simpa only [Loop.one_mul] using (z.slide a 1 x).1
      have eval1 : g.val 1 = h.val 1 := Loop.mul_right_cancel
        ((trans g (Quotient.out q)).symm.trans (eqv.trans (trans h (Quotient.out q))))
      have egh : g = h := Subtype.ext (Equiv.Perm.ext fun x =>
        (trans g x).trans ((congrArg (· * x) eval1).trans (trans h x).symm))
      exact congrArg (Prod.mk q) egh
    · intro x
      have eqp : z.proj x = z.proj (Quotient.out (z.proj x)) := (Quotient.out_eq _).symm
      obtain ⟨g, hg⟩ := z.proj_eq.mp eqp
      exact ⟨(z.proj x, g), hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_zpowers]

/-- If the associator of `c,a,e` is central in the loop under consideration and `c³ = 1`,
its translation also has cube one. The right inner mapping sends `c` to `c*z`. -/
theorem translation_cube_of_associator {c a e : L} (hc : c ∈ commutant L)
    (hc3 : c * (c * c) = 1) (hae : (c * a) * e = (c * (a * e)) * z.val) :
    Lperm z.val ^ 3 = 1 := by
  let h := (mltRight (a * e))⁻¹ * mltRight e * mltRight a
  have act (x : L) : h.val x * (a * e) = (x * a) * e := by
    exact (Rperm (a * e)).apply_symm_apply _
  have hh : h ∈ inn L := mem_inn_iff.mpr (Loop.mul_right_cancel
    ((act 1).trans (by rw [Loop.one_mul, Loop.one_mul])))
  have hcz : h.val c = z.val * c := by
    apply Loop.mul_right_cancel (a := a * e)
    rw [act, hae, ← z.property.1 (c * (a * e)), (z.property.2 c (a * e)).1]
  have cube := inn_image_commutant_cube hh hc hc3 1
  simp only [Loop.mul_one, hcz] at cube
  have htrans : Lperm (z.val * c) = Lperm z.val * Lperm c :=
    Equiv.Perm.ext fun x => (z.property.2 c x).1
  have hcomm : Commute (Lperm z.val) (Lperm c) := Equiv.Perm.ext fun x => by
    change z.val * (c * x) = c * (z.val * x)
    rw [← (z.property.2 c x).1, z.property.1 c, (z.property.2 c x).2.1]
  have ht : Lperm (z.val * c) ^ 3 = 1 := by
    rw [← Lperm_loopPow, show loopPow (z.val * c) 3 = 1 from
      (congrArg (fun w => (z.val * c) * ((z.val * c) * w))
        (Loop.mul_one (z.val * c))).trans cube, Lperm_one]
  rwa [htrans, hcomm.mul_pow, Lperm_pow_three_eq_Lperm_cube hc, hc3, Lperm_one, mul_one] at ht

private theorem commute_mlt (f : z.T) {g : Equiv.Perm L} (hg : g ∈ mlt L) :
    Commute g f.val := by
  have hcentral : f.val ∈ Subgroup.centralizer (mlt L : Set (Equiv.Perm L)) := by
    rw [mlt, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact Equiv.Perm.ext fun x => (z.slide f a x).2.symm
    · exact Equiv.Perm.ext fun x => (z.slide f x a).1.symm
  exact Subgroup.mem_centralizer_iff.mp hcentral g hg

private theorem groupImage_action {K : Type*} [Group K] (π : L → K)
    (hm : ∀ x y, π (x * y) = π x * π y) {g : Equiv.Perm L} (hg : g ∈ mlt L) :
    ∃ b d : K, ∀ x : L, π (g x) = b * π x * d := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨π x, 1, fun y => by rw [Lperm_apply, hm, mul_one]⟩
    · exact ⟨1, π x, fun y => by rw [Rperm_apply, hm, one_mul]⟩
  | one => exact ⟨1, 1, fun _ => by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨b₁, d₁, h₁⟩ := ha
    obtain ⟨b₂, d₂, h₂⟩ := hb
    exact ⟨b₁ * b₂, d₂ * d₁, fun x => by rw [Equiv.Perm.mul_apply, h₁, h₂]; simp [mul_assoc]⟩
  | inv g _ hg =>
    obtain ⟨b, d, h⟩ := hg
    refine ⟨b⁻¹, d⁻¹, fun x => ?_⟩
    have he := h (g.symm x)
    rw [Equiv.apply_symm_apply] at he
    exact (eq_inv_mul_iff_mul_eq.mpr (eq_mul_inv_iff_mul_eq.mpr he.symm) :
      π (g.symm x) = b⁻¹ * (π x * d⁻¹)) |>.trans (mul_assoc _ _ _).symm

/-- A central cyclic extension of an associative 3-group by an element of exponent three
has a 3-group as its multiplication group. On each fiber, a permutation acting trivially
on the quotient acts as a power of the same central translation. -/
theorem isPGroup_mlt_of_groupImage [Finite L] {K : Type*} [Group K] [Finite K]
    (π : L → K) (hm : ∀ x y, π (x * y) = π x * π y)
    (fib : ∀ x y, π x = π y → z.proj x = z.proj y)
    (hcube : Lperm z.val ^ 3 = 1) (hp : IsPGroup 3 K) : IsPGroup 3 (mlt L) := by
  have hT : IsPGroup 3 z.T := isPGroup_iff_card_dvd_pow.mpr ⟨1, by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hcube⟩
  obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hp
  obtain ⟨m, hmT⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hT
  intro g
  obtain ⟨b, d, hg⟩ := groupImage_action π hm g.property
  have image_pow (n : ℕ) (x : L) : π ((g.val ^ n) x) = b ^ n * π x * d ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g.val, Equiv.Perm.mul_apply, hg, ih, pow_succ' b, pow_succ d]
      simp only [mul_assoc]
  let u := g ^ (3 ^ k)
  have uf (x : L) : ∃ f : z.T, f.val x = u.val x := by
    apply z.proj_eq.mp
    apply fib
    change π ((g.val ^ (3 ^ k)) x) = π x
    rw [image_pow, hk b, hk d, one_mul, mul_one]
  refine ⟨k + m, Subtype.ext (Equiv.Perm.ext fun x => ?_)⟩
  obtain ⟨f, hf⟩ := uf x
  have comm := z.commute_mlt f u.property
  have same (r : ℕ) : (u.val ^ r) x = (f.val ^ r) x := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ' u.val, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply,
        (comm.pow_right r).eq, Equiv.Perm.mul_apply, ← hf, ← Equiv.Perm.mul_apply, ← pow_succ]
  change (g.val ^ (3 ^ (k + m))) x = x
  rw [pow_add, pow_mul]
  change (u.val ^ (3 ^ m)) x = x
  rw [same, show f.val ^ (3 ^ m) = 1 from congrArg Subtype.val (hmT f)]
  rfl

end CentralElement

end Doro
