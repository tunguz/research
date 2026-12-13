import DoroPilot.CoreTransfer

/-!
# Coprime generators in the nontrivial classified cases of Lemma 3.3

The nonabelian cases of Grishkov–Zavarnitsine, *Sylow's theorem for Moufang loops*,
§3 Lemma 4, have associated loops a finite nonabelian simple group or a projective
norm-one split octonion loop. We prove the generation fact for each explicit model.
-/

namespace Doro

/-- The prime-to-three elements generate any finite nonabelian simple group. -/
theorem simple_coprime_generates (T : Type*) [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬ IsMulCommutative T) :
    Subgroup.closure {x : T | Nat.Coprime 3 (orderOf x)} = ⊤ := by
  let X : Set T := {x | Nat.Coprime 3 (orderOf x)}
  have heq : Group.conjugatesOfSet X = X := by
    apply Set.Subset.antisymm _ Group.subset_conjugatesOfSet
    intro y hy
    obtain ⟨x, hx, u, hu⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    change Nat.Coprime 3 (orderOf y)
    rw [← SemiconjBy.orderOf_eq (u : T) hu]
    exact hx
  change Subgroup.closure X = ⊤
  rw [← heq, ← Subgroup.normalClosure]
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure X)).resolve_left
  intro hbot
  have hx := Subgroup.normalClosure_eq_bot_iff.mp hbot
  have hp : IsPGroup 3 T := by
    apply isPGroup_iff_card_dvd_pow.mpr
    apply (Nat.exists_dvd_pow_iff Nat.card_pos.ne' (by decide : 3 ≠ 0)).mpr
    intro p h
    have pp := Nat.prime_of_mem_primeFactors h
    have : Fact p.Prime := ⟨pp⟩
    by_contra h3
    have pne : 3 ≠ p := by rintro rfl; norm_num at h3
    obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card' (G := T) p (Nat.dvd_of_mem_primeFactors h)
    have hx1 : x = 1 := hx (show x ∈ X by
      change Nat.Coprime 3 (orderOf x)
      rw [hxord]
      exact (Nat.coprime_primes (by decide) pp).mpr pne)
    rw [hx1, orderOf_one] at hxord
    exact pp.ne_one hxord.symm
  exact hn (Subgroup.center_eq_top_iff.mp <|
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T)).resolve_left
      hp.bot_lt_center.ne')

/-- Generation using the identity and binary products. This formulation also works for
loop models whose multiplication is not associative. -/
def PrimeToThreeGenerated (X : Type*) [One X] [Mul X] (coprime : X → Prop) : Prop :=
  ∀ P : X → Prop, P 1 → (∀ x, coprime x → P x) →
    (∀ x y, P x → P y → P (x * y)) → ∀ x, P x

theorem simple_primeToThreeGenerated (T : Type*) [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬ IsMulCommutative T) :
    PrimeToThreeGenerated T (fun x => Nat.Coprime 3 (orderOf x)) := by
  intro P one gen mul
  let B : Submonoid T := { carrier := {x | P x}, one_mem' := one, mul_mem' := mul _ _ }
  have h : Submonoid.closure {x : T | Nat.Coprime 3 (orderOf x)} ≤ B :=
    Submonoid.closure_le.mpr fun x hx => gen x hx
  rw [← Subgroup.closure_toSubmonoid_of_finite, simple_coprime_generates T hn] at h
  exact fun _ => h (by trivial)

/-- Transfer the generation criterion along a surjective map of unital magmas. -/
theorem PrimeToThreeGenerated.map {X Y : Type*} [Mul X] [One X] [Mul Y] [One Y]
    {S : X → Prop} {T : Y → Prop} (h : PrimeToThreeGenerated X S)
    (f : X → Y) (onto : Function.Surjective f) (one : f 1 = 1)
    (mul : ∀ x y, f (x * y) = f x * f y) (coprime : ∀ x, S x → T (f x)) :
    PrimeToThreeGenerated Y T := by
  intro P h1 hs hm y
  obtain ⟨x,rfl⟩ := onto y
  apply h (fun x => P (f x)) (one ▸ h1) (fun x hx => hs (f x) (coprime x hx))
  intro a b ha hb
  rw [mul]
  exact hm _ _ ha hb

namespace Zorn

/-- Coordinates in the off-diagonal vector spaces of a Zorn matrix. -/
abbrev Vec (F : Type*) := F × F × F

variable {F : Type*} [Field F]

def dot (a b : Vec F) : F := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def cross (a b : Vec F) : Vec F :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

def scale (r : F) (a : Vec F) : Vec F := (r*a.1, r*a.2.1, r*a.2.2)

/-- Top-left scalar, top-right vector, bottom-left vector, bottom-right scalar. -/
@[ext] structure Matrix (F : Type*) where
  a : F
  α : Vec F
  β : Vec F
  b : F

def mul (u v : Matrix F) : Matrix F :=
  ⟨u.a*v.a + dot u.α v.β, scale u.a v.α + scale v.b u.α - cross u.β v.β,
   scale v.a u.β + scale u.b v.β + cross u.α v.α, u.b*v.b + dot u.β v.α⟩

def norm (x : Matrix F) := x.a*x.b - dot x.α x.β

def negOne : Matrix F := ⟨-1, 0, 0, -1⟩

def neg (x : Matrix F) : Matrix F := ⟨-x.a, -x.α, -x.β, -x.b⟩

theorem norm_mul (x y : Matrix F) : norm (mul x y) = norm x * norm y := by
  dsimp [norm, mul, dot, scale, cross]
  ring

private theorem norm_neg (x : Matrix F) : norm (neg x) = norm x := by
  dsimp [norm, neg, dot]
  ring

private theorem square_of_trace_zero (x : Matrix F) (h : norm x = 1) (ht : x.a + x.b = 0) :
    mul x x = negOne := by
  have hb : x.b = -x.a := eq_neg_of_add_eq_zero_left (add_comm x.b x.a ▸ ht)
  dsimp [norm, dot] at h
  rw [hb] at h
  ext <;> dsimp [mul, scale, cross, dot, negOne] <;> (try rw [hb]) <;>
    first | linear_combination -h | ring

private theorem exists_orthogonal_pair (α β : Vec F) :
    ∃ γ δ : Vec F, dot γ δ = -1 ∧ dot γ β + dot δ α = 0 := by
  by_cases h₁ : α.1 = 0
  · by_cases h₂ : α.2.1 = 0
    · by_cases h₃ : α.2.2 = 0
      · by_cases hβ : β.1 = 0
        · exact ⟨(1,0,0),(-1,0,0),by simp [dot],by simp [dot,h₁,hβ]⟩
        · refine ⟨(-β.2.1 / β.1,1,0),(0,-1,0),by simp [dot],?_⟩
          simp [dot,h₁,h₂,hβ]
      · refine ⟨(1,0,0),(-1,0,(α.1-β.1)/α.2.2),by simp [dot],?_⟩
        simp [dot,h₃]
        ring
    · refine ⟨(1,0,0),(-1,(α.1-β.1)/α.2.1,0),by simp [dot],?_⟩
      simp [dot,h₂]
      ring
  · refine ⟨(0,1,0),((α.2.1-β.2.1)/α.1,-1,0),by simp [dot],?_⟩
    simp [dot,h₁]
    ring

/-- Every norm-one split octonion is a product of two norm-one elements of square -1.
This coordinate identity holds over every field, including fields of characteristic two. -/
theorem factor_into_projective_involutions (x : Matrix F) (hx : norm x = 1) :
    ∃ u v : Matrix F, norm u = 1 ∧ norm v = 1 ∧ mul u u = negOne ∧ mul v v = negOne ∧
      mul u v = x := by
  obtain ⟨γ,δ,hpair,horth⟩ := exists_orthogonal_pair x.α x.β
  let u : Matrix F := ⟨0, γ, δ, 0⟩
  let v := mul (neg u) x
  have hu : norm u = 1 := by simp [norm,u,hpair]
  have hv : norm v = 1 := by rw [show v = mul (neg u) x from rfl,norm_mul,norm_neg,hu,hx,one_mul]
  have htr : v.a + v.b = 0 := by
    dsimp [v,mul,neg,u,dot] at *
    linear_combination -horth
  refine ⟨u,v,hu,hv,square_of_trace_zero u hu (by simp [u]),square_of_trace_zero v hv htr,?_⟩
  dsimp [dot] at hpair
  ext <;> dsimp [u,v,mul,neg,scale,cross,dot] <;>
    first | linear_combination -x.a * hpair | linear_combination -x.b * hpair |
      linear_combination -x.α.1 * hpair | linear_combination -x.α.2.1 * hpair |
      linear_combination -x.α.2.2 * hpair | linear_combination -x.β.1 * hpair |
      linear_combination -x.β.2.1 * hpair | linear_combination -x.β.2.2 * hpair

/-- Norm-one split octonions over the field. -/
abbrev NormOne (F : Type*) [Field F] := {x : Matrix F // norm x = 1}

def oneMatrix : Matrix F := ⟨1,0,0,1⟩

instance : One (NormOne F) := ⟨⟨oneMatrix, by simp [norm,oneMatrix,dot]⟩⟩

instance : Mul (NormOne F) := ⟨fun x y =>
  ⟨mul x.val y.val, by rw [norm_mul,x.property,y.property,one_mul]⟩⟩

def sign (x : NormOne F) : NormOne F := ⟨neg x.val, (norm_neg _).trans x.property⟩

private theorem sign_sign (x : NormOne F) : sign (sign x) = x := by
  apply Subtype.ext
  ext <;> simp [sign,neg]

private theorem sign_mul (x y : NormOne F) : sign x * y = sign (x*y) := by
  apply Subtype.ext
  change mul (neg x.val) y.val = neg (mul x.val y.val)
  ext <;> dsimp [mul,neg,dot,scale,cross] <;> ring

private theorem mul_sign (x y : NormOne F) : x * sign y = sign (x*y) := by
  apply Subtype.ext
  change mul x.val (neg y.val) = neg (mul x.val y.val)
  ext <;> dsimp [mul,neg,dot,scale,cross] <;> ring

def scalarSigns (F : Type*) [Field F] : Setoid (NormOne F) where
  r x y := x = y ∨ x = sign y
  iseqv := {
    refl := fun x => Or.inl rfl
    symm := by
      rintro x y (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (sign_sign _).symm
    trans := by
      rintro x y z (rfl|rfl) (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (sign_sign _)
  }

/-- Projective norm-one Zorn matrices, identifying exactly the two scalar signs. -/
def Paige (F : Type*) [Field F] := Quotient (scalarSigns F)

def project (x : NormOne F) : Paige F := Quotient.mk _ x

instance : One (Paige F) := ⟨project 1⟩

instance : Mul (Paige F) where
  mul x y := Quotient.liftOn₂ x y (fun u v => project (u*v)) (by
    intro u v r s hu hv
    apply Quotient.sound
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_sign _ _)
    · exact Or.inr (sign_mul _ _)
    · exact Or.inl (by rw [sign_mul,mul_sign,sign_sign]))

private theorem square_projects_to_one (x : NormOne F) (h : mul x.val x.val = negOne) :
    project x * project x = 1 := by
  change project (x*x) = project 1
  apply Quotient.sound
  apply Or.inr
  apply Subtype.ext
  change mul x.val x.val = neg oneMatrix
  rw [h]
  ext <;> simp [negOne,neg,oneMatrix]

/-- Every element of the Paige loop is a product of two elements whose square is one.
Characteristic two is included: identifying scalar signs is then the equality relation. -/
theorem paige_two_involutions (x : Paige F) :
    ∃ u v : Paige F, u*u = 1 ∧ v*v = 1 ∧ u*v = x := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  obtain ⟨u,v,hu,hv,su,sv,m⟩ := factor_into_projective_involutions a.val a.property
  refine ⟨project ⟨u,hu⟩,project ⟨v,hv⟩,square_projects_to_one _ su,square_projects_to_one _ sv,?_⟩
  exact congrArg project (Subtype.ext m)

theorem paige_primeToThreeGenerated (F : Type*) [Field F] :
    PrimeToThreeGenerated (Paige F) (fun x => x*x = 1) := by
  intro P _ invol prod x
  obtain ⟨u,v,hu,hv,rfl⟩ := paige_two_involutions x
  exact prod u v (invol u hu) (invol v hv)

end Zorn

namespace CoordinateTriple

variable {T : Type*} [Group T]

/-- The underlying group in the coordinate-permutation case of simple triality. -/
abbrev Triple (T : Type*) := T × T × T

/-- Grishkov–Zavarnitsine's action of the transposition. -/
def swap (T : Type*) [Group T] : MulAut (Triple T) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Grishkov–Zavarnitsine's action of the three-cycle. -/
def rotate (T : Type*) [Group T] : MulAut (Triple T) where
  toFun x := (x.2.2,x.1,x.2.1)
  invFun x := (x.2.1,x.2.2,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- With right triality multiplication, the first coordinate of the loop element
is the inverse of its parameter. -/
def encode (t : T) : Triple T := (t⁻¹,t,1)

theorem encode_injective : Function.Injective (encode (T := T)) :=
  fun _ _ h => congrArg (fun x : Triple T => x.2.1) h

theorem encode_one : encode (1 : T) = 1 := by simp [encode]

theorem encode_pow (t : T) (n : ℕ) : encode (t ^ n) = encode t ^ n := by
  simp [encode, inv_pow, Prod.pow_def]

/-- These are exactly the elements of the form `g⁻¹g^σ`. -/
theorem range_encode :
    Set.range (encode (T := T)) = Set.range (fun g : Triple T => g⁻¹ * swap T g) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨(t,1,1),by simp [swap,encode,Prod.mul_def]⟩
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    exact ⟨b⁻¹*a,by simp [swap,encode,Prod.mul_def]⟩

/-- The triality loop product is ordinary multiplication of the parameters. -/
theorem encode_mul (t u : T) :
    encode (t*u) = (rotate T (encode t))⁻¹ * encode u * (rotate T (rotate T (encode t)))⁻¹ := by
  simp [encode,rotate,Prod.mul_def]

/-- Identification with the associated loop survives an arbitrary group isomorphism
intertwining the two frame automorphisms. The third assertion gives ordinary
group powers on every encoded element. -/
theorem model_of_equivariant_equiv {B : Type*} [Group B] (e : B ≃* Triple T) (r s : MulAut B)
    (hr : ∀ x, e (r x) = rotate T (e x)) (hs : ∀ x, e (s x) = swap T (e x)) :
    ∃ φ : T → B, Function.Injective φ ∧ φ 1 = 1 ∧
      (∀ (t : T) (n : ℕ), φ (t ^ n) = (φ t)^n) ∧
      Set.range φ = Set.range (fun g : B => g⁻¹ * s g) ∧
      ∀ t u : T, φ (t*u) = (r (φ t))⁻¹ * φ u * (r (r (φ t)))⁻¹ := by
  let φ : T → B := fun t => e.symm (encode t)
  refine ⟨φ, e.symm.injective.comp encode_injective, ?_, ?_,?_,?_⟩
  · exact (congrArg e.symm encode_one).trans e.symm.map_one
  · intro t n
    exact (congrArg e.symm (encode_pow t n)).trans (map_pow e.symm _ n)
  · ext b
    constructor
    · rintro ⟨t,rfl⟩
      have h : encode t ∈ Set.range (fun g : Triple T => g⁻¹ * swap T g) := by
        rw [← range_encode]
        exact Set.mem_range_self t
      obtain ⟨g,hg⟩ := h
      refine ⟨e.symm g, e.injective ?_⟩
      simpa [φ,hs] using hg
    · rintro ⟨g,rfl⟩
      have h : (e g)⁻¹ * swap T (e g) ∈ Set.range (encode (T := T)) := by
        rw [range_encode]
        exact Set.mem_range_self (e g)
      obtain ⟨t,ht⟩ := h
      exact ⟨t,e.injective (by simpa [φ,hs] using ht)⟩
  · intro t u
    exact e.injective (by simpa [φ,hr] using encode_mul t u)

end CoordinateTriple
end Doro
