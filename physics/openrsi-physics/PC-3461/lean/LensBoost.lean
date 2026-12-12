import NonKerr

/- Pointwise algebra of the leaf-preservation argument. The ambient
space has a null pair l,n and a positive-definite vertical subspace V.
The metric and curvature are real multilinear forms. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.LensBoost

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev Tensor4 (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ

structure Curvature (R : Tensor4 E) : Prop where
  alt : ∀ a b c d, R a b c d = -R b a c d
  last : ∀ a b c d, R a b c d = -R a b d c
  pair : ∀ a b c d, R a b c d = R c d a b
  bianchi : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0

def Preserves (R : Tensor4 E) (A : Module.End ℝ E) : Prop :=
  ∀ a b c d, R (A a) b c d + R a (A b) c d + R a b (A c) d + R a b c (A d) = 0

variable {R : Tensor4 E} {A B : Module.End ℝ E} {V : Submodule ℝ E} {l n X : E}

/-- Infinitesimal invariance of a full curvature tensor under a
nontrivial null rotation implies the mixed skew block is zero. -/
theorem null_rotation (h : Curvature R) (hA : Preserves R A)
    (hX : X ∈ V) (p : E → ℝ) (hp : 0 < p X)
    (hl : A l = 0) (hn : A n = -X) (hu : ∀ u ∈ V, A u = p u • l) :
    ∀ z ∈ V, ∀ u ∈ V, R l n z u = 0 := by
  let S := fun z u : V => R l z n u
  let T := fun z u : V => R l n z u / 2
  let D := R l n n l
  have skew (u : V) : R l X n u - R l u n X = 2*(R l n X u / 2) := by
    linarith only [h.bianchi l X n u, h.last l n u X, h.last l u X n]
  have first (u : V) : D*p u - R l X n u - 2*(R l n X u/2) = 0 := by
    have e := hA l n n u
    simp only [hl, hn, hu u u.property, map_zero, LinearMap.zero_apply,
      map_neg, LinearMap.neg_apply, map_smul, smul_eq_mul] at e
    unfold D
    linarith only [e]
  have second (z u : V) :
      -2*p X*(R l n z u/2) + p z*R l u n X - p u*R l z n X = 0 := by
    have e := hA n X z u
    simp only [hn, hu X hX, hu z z.property, hu u u.property, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    rw [h.pair (-X) X z u, map_neg, LinearMap.neg_apply, h.pair z u X X] at e
    have ex : R X X z u = 0 := by linarith only [h.alt X X z u]
    rw [ex, h.alt n l z u, h.pair n X l u, h.last n X z l, h.pair n X l z] at e
    linarith only [e]
  have hz := NonKerr.null_rotation_forces_zero (V := V) (X := ⟨X,hX⟩)
    (p := fun u => p u) (S := S) (T := T) (D := D) hp skew first second
  intro z hzv u huv
  exact (div_eq_zero_iff.mp (hz ⟨z,hzv⟩ ⟨u,huv⟩)).resolve_right (by norm_num)

def comm (B A : Module.End ℝ E) : Module.End ℝ E := B*A-A*B

private theorem bracket (h : Curvature R) (hB : Preserves R B) (hA : Preserves R A) :
    Preserves R (comm B A) := by
  intro a b c d
  simp only [comm, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  rw [h.pair (_-_) b c d, map_sub, LinearMap.sub_apply, h.pair c d (B (A a)) b,
    h.pair c d (A (B a)) b]
  linear_combination hB (A a) b c d + hB a (A b) c d + hB a b (A c) d + hB a b c (A d)
    - hA (B a) b c d - hA a (B b) c d - hA a b (B c) d - hA a b c (B d)

private theorem plus (hB : Preserves R B) (hA : Preserves R A) :
    Preserves R (B+A) := by
  intro a b c d
  simp only [LinearMap.add_apply, map_add]
  linarith only [hB a b c d,hA a b c d]

variable {g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- A null frame together with the curvature-preserving generator of
the boosts fixing the vertical space pointwise. -/
structure Frame (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (V : Submodule ℝ E) (l n : E)
    (B : Module.End ℝ E) : Prop where
  sym : ∀ x y, g x y = g y x
  dual : g l n = 1
  lv : ∀ u ∈ V, g u l = 0
  nv : ∀ u ∈ V, g u n = 0
  pos : ∀ u ∈ V, u ≠ 0 → 0 < g u u
  split : ∀ u, ∃ x ∈ V, u = g u n • l + g u l • n + x
  bl : B l = l
  bn : B n = -n
  bv : ∀ u ∈ V, B u = 0

private theorem Frame.swap (f : Frame g V l n B) : Frame g V n l (-B) := by
  refine ⟨f.sym, by rw [f.sym,f.dual], f.nv, f.lv, f.pos, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨x,hx,ex⟩ := f.split u
    exact ⟨x,hx, by rw [add_comm (_ • n) (_ • l)]; exact ex⟩
  · simp [f.bn]
  · simp [f.bl]
  · intro u hu
    simp [f.bv u hu]

def Skew (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : Module.End ℝ E) : Prop :=
  ∀ u v, g (A u) v + g u (A v) = 0

/-- The projection onto boost weight +1, times two. Its action on n
is twice the vertical component of A n. -/
private theorem fix_second (f : Frame g V l n B) (h : Curvature R)
    (hB : Preserves R B) (hA : Preserves R A) (sk : Skew g A)
    (ht : ∃ z ∈ V, ∃ u ∈ V, R l n z u ≠ 0) : A n = g (A n) l • n := by
  let N := comm B (comm B A) + comm B A
  have hN : Preserves R N := plus (bracket h hB (bracket h hB hA)) (bracket h hB hA)
  have nn : g (A n) n = 0 := by linarith only [sk n n, f.sym (A n) n]
  have ll : g (A l) l = 0 := by linarith only [sk l l, f.sym (A l) l]
  obtain ⟨x,hx,ex⟩ := f.split (A n)
  obtain ⟨y,hy,ey⟩ := f.split (A l)
  simp only [nn, zero_smul, zero_add] at ex
  simp only [ll, zero_smul, add_zero] at ey
  have el : N l = 0 := by
    simp only [N, comm, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      map_sub, f.bl]
    conv_lhs => simp only [show B (A l) = g (A l) n • l by
      conv_lhs => rw [ey]
      rw [map_add, map_smul, f.bl, f.bv y hy, add_zero], map_smul, f.bl]
    module
  have en : N n = -((-2:ℝ) • x) := by
    have hbn : B (A n) = g (A n) l • (-n) := by
      conv_lhs => rw [ex]
      rw [map_add, map_smul, f.bn, f.bv x hx, add_zero]
    simp only [N, comm, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      map_sub, map_neg, f.bn, hbn, map_smul]
    generalize g (A n) l = c at ex ⊢
    rw [ex]
    module
  have eu (u : E) (hu : u ∈ V) : N u = (2*g (A u) n) • l := by
    obtain ⟨v,hv,ev⟩ := f.split (A u)
    have hbu : B (A u) = g (A u) n • l + g (A u) l • (-n) := by
      conv_lhs => rw [ev]
      rw [map_add, map_add, map_smul, map_smul, f.bl, f.bn, f.bv v hv, add_zero]
    simp only [N, comm, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      map_sub, map_neg, map_add, f.bv u hu, map_zero, hbu, map_smul, f.bl, f.bn]
    module
  by_cases hz : x = 0
  · simpa only [hz, add_zero] using ex
  have ep : g (A x) n = -g x x := by
    have eq := sk x n
    rw [ex, map_add, map_smul, smul_eq_mul, f.nv x hx, mul_zero, zero_add] at eq
    linarith
  have hp : 0 < 2*g (A ((-2:ℝ) • x)) n := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, ep]
    linarith only [f.pos x hx hz]
  obtain ⟨z,hzv,u,huv,hzu⟩ := ht
  exact False.elim (hzu (null_rotation h hN (V.smul_mem (-2:ℝ) hx)
    (fun w => 2*g (A w) n) hp el en eu z hzv u huv))

/-- A nonzero normalized pure boost satisfies A³ = A. If it preserves
curvature and the skew block is nonzero, its kernel is exactly the
vertical space. No spectral or generic-rank hypotheses are needed. -/
theorem kernel (f : Frame g V l n B) (h : Curvature R)
    (hB : Preserves R B) (hA : Preserves R A) (sk : Skew g A)
    (ht : ∃ z ∈ V, ∃ u ∈ V, R l n z u ≠ 0)
    (nz : A ≠ 0) (cube : ∀ x, A (A (A x)) = A x) : LinearMap.ker A = V := by
  have hB' : Preserves R (-B) := by
    intro a b c d
    simp only [LinearMap.neg_apply]
    rw [h.pair (-(B a)) b c d, map_neg, LinearMap.neg_apply, h.pair c d (B a) b]
    simp only [map_neg, LinearMap.neg_apply]
    linarith only [hB a b c d]
  have ht' : ∃ z ∈ V, ∃ u ∈ V, R n l z u ≠ 0 := by
    obtain ⟨z,hz,u,hu,hzu⟩ := ht
    exact ⟨z,hz,u,hu,by rw [h.alt n l z u]; exact neg_ne_zero.mpr hzu⟩
  have el := fix_second f.swap h hB' hA sk ht'
  have en := fix_second f h hB hA sk ht
  have vert (x : E) (hx : x ∈ V) : A x ∈ V := by
    have hl : g (A x) l = 0 := by
      have e := sk x l
      rwa [el, map_smul, smul_eq_mul, f.lv x hx, mul_zero, add_zero] at e
    have hn : g (A x) n = 0 := by
      have e := sk x n
      rwa [en, map_smul, smul_eq_mul, f.nv x hx, mul_zero, add_zero] at e
    obtain ⟨y,hy,ey⟩ := f.split (A x)
    rw [hl, hn, zero_smul, zero_smul, zero_add, zero_add] at ey
    exact ey.symm ▸ hy
  have kill (x : E) (hx : x ∈ V) : A x = 0 := by
    by_contra hn
    have h₁ := f.pos (A x) (vert x hx) hn
    have h₂ : 0 ≤ g (A (A x)) (A (A x)) := by
      by_cases he : A (A x) = 0
      · simp [he]
      exact (f.pos _ (vert _ (vert x hx)) he).le
    have e := sk (A x) (A (A x))
    rw [cube] at e
    linarith
  have bal : g (A l) n + g (A n) l = 0 := by
    rw [f.sym (A n) l]
    exact sk l n
  have cl : g (A l) n ≠ 0 := by
    intro eq
    have eq' : g (A n) l = 0 := by linarith
    apply nz
    ext x
    obtain ⟨y,hy,ey⟩ := f.split x
    conv_lhs => rw [ey]
    rw [map_add, map_add, map_smul, map_smul, kill y hy, el, en, eq, eq']
    simp
  have cn : g (A n) l ≠ 0 := fun he => cl (by linarith)
  ext x
  rw [LinearMap.mem_ker]
  refine ⟨fun hx => ?_, kill x⟩
  have hl := sk x l
  have hn := sk x n
  rw [hx, map_zero, LinearMap.zero_apply, zero_add, el, map_smul, smul_eq_mul] at hl
  rw [hx, map_zero, LinearMap.zero_apply, zero_add, en, map_smul, smul_eq_mul] at hn
  obtain ⟨y,hy,ey⟩ := f.split x
  rw [(mul_eq_zero.mp hl).resolve_left cl, (mul_eq_zero.mp hn).resolve_left cn,
    zero_smul, zero_smul, zero_add, zero_add] at ey
  exact ey.symm ▸ hy

private theorem Frame.skew (f : Frame g V l n B) : Skew g B := by
  have e (x : E) : B x = g x n • l + g x l • (-n) := by
    obtain ⟨v,hv,ev⟩ := f.split x
    conv_lhs => rw [ev]
    rw [map_add, map_add, map_smul, map_smul, f.bl, f.bn, f.bv v hv, add_zero]
  intro x y
  rw [e x, e y]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_neg, LinearMap.neg_apply]
  rw [f.sym l y, f.sym n y]
  ring

private theorem Frame.cube (f : Frame g V l n B) (x : E) : B (B (B x)) = B x := by
  obtain ⟨v,hv,ev⟩ := f.split x
  rw [ev]
  simp only [map_add, map_smul, map_neg, f.bl, f.bn, f.bv v hv, map_zero, neg_neg]

private theorem Frame.zero_iff (f : Frame g V l n B) (x : E) : B x = 0 ↔ x ∈ V := by
  refine ⟨fun hx => ?_, f.bv x⟩
  have hl := f.skew x l
  have hn := f.skew x n
  rw [hx, map_zero, LinearMap.zero_apply, zero_add, f.bl] at hl
  rw [hx, map_zero, LinearMap.zero_apply, zero_add, f.bn, map_neg, neg_eq_zero] at hn
  obtain ⟨y,hy,ey⟩ := f.split x
  rw [hl, hn, zero_smul, zero_smul, zero_add, zero_add] at ey
  exact ey.symm ▸ hy

/-- A linear isomorphism preserving metric and curvature carries the
vertical space onto the target vertical space. Only the source needs
a nonzero mixed skew block. This is the pointwise statement applied to
the differential of a spacetime isometry. -/
theorem vertical_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {g' : F →ₗ[ℝ] F →ₗ[ℝ] ℝ} {W : Submodule ℝ F} {l' n' : F}
    {C : Module.End ℝ F} {R' : Tensor4 F}
    (f : Frame g V l n B) (f' : Frame g' W l' n' C)
    (h : Curvature R) (hB : Preserves R B) (hC : Preserves R' C)
    (ht : ∃ z ∈ V, ∃ u ∈ V, R l n z u ≠ 0)
    (φ : E ≃ₗ[ℝ] F) (met : ∀ x y, g x y = g' (φ x) (φ y))
    (curv : ∀ a b c d, R a b c d = R' (φ a) (φ b) (φ c) (φ d)) (x : E) :
    φ x ∈ W ↔ x ∈ V := by
  let A := φ.symm.toLinearMap.comp (C.comp φ.toLinearMap)
  have conj (u : E) : φ (A u) = C (φ u) := φ.apply_symm_apply _
  have hA : Preserves R A := by
    intro a b c d
    simp only [curv, conj]
    exact hC _ _ _ _
  have sk : Skew g A := by
    intro u v
    simp only [met, conj]
    exact f'.skew _ _
  have nz : A ≠ 0 := by
    intro h0
    have e := conj (φ.symm l')
    rw [h0, LinearMap.zero_apply, map_zero, φ.apply_symm_apply, f'.bl] at e
    have bad := f'.dual
    rw [← e, map_zero, LinearMap.zero_apply] at bad
    exact zero_ne_one bad
  have cube (u : E) : A (A (A u)) = A u := by
    apply φ.injective
    simp only [conj, f'.cube]
  rw [← kernel f h hB hA sk ht nz cube, LinearMap.mem_ker,
    ← f'.zero_iff, ← conj, map_eq_zero_iff φ φ.injective]

#print axioms null_rotation
#print axioms kernel
#print axioms vertical_iff
end PC3461.LensBoost
end
