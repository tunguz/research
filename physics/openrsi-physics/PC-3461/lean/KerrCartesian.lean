import KerrDisk

/- A single rational formula regular jointly in ε, transverse disk
coordinates and velocities, including both rotation axes. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Kerr.Signs
open Global AdSGeometry Atlas
variable {p : Horizon} (d : Signs p) {s : ℝ} {a : State}

def X (s : ℝ) (a : State) := Disk.point s (Disk.t (plane a.2.1))
def Y (s : ℝ) (a : State) := Disk.dx s (plane a.2.1) (vel a.2.2)
def U (p : Horizon) (a : State) := r a.2.1/p.c
def T (p : Horizon) (a : State) := p.square (U p a) a.1
def L (p : Horizon) (a : State) := p.linTerm (U p a) a.1
def H (p : Horizon) (a : State) := correction p (U p a) (v a.2.2) a.1
def F (s : ℝ) (a : State) := d.W s (plane a.2.1) (vel a.2.2)
def B (s : ℝ) (a : State) := N s (plane a.2.1) (vel a.2.2)
def disk (s : ℝ) (a : State) :=
  -p.Λ*regular p (X s a) (U p a) (v a.2.2) (r a.2.2/p.c) (Y s a) (d.F s a) (B s a) a.1

theorem sX : ContDiffAt ℝ ω (X s) a := by
  unfold X Disk.point line Disk.t plane sector bundle
  fun_prop
theorem sY : ContDiffAt ℝ ω (Y s) a := by
  unfold Y Disk.dx Disk.r plane sector bundle vel
  fun_prop
theorem sT (p : Horizon) : ContDiffAt ℝ ω (T p) a := by
  unfold T Horizon.square U
  fun_prop (disch := exact p.pc.ne')
theorem sL (p : Horizon) : ContDiffAt ℝ ω (L p) a := by
  unfold L Horizon.linTerm U
  fun_prop (disch := exact p.pc.ne')
theorem sF (s : ℝ) (i : Fin 2) : ContDiffAt ℝ ω (fun b => d.F s b i) a := by
  unfold F W
  by_cases hs : s=1
  · fin_cases i <;> simp [hs,Disk.j,Disk.t,plane,sector,bundle,vel] <;> fun_prop
  fin_cases i <;> simp [hs,Disk.j,Disk.t,plane,sector,bundle,vel] <;> fun_prop

theorem sB (s : ℝ) (hx : a.2.1 ∈ dom) (i : Fin 2) :
    ContDiffAt ℝ ω (fun b => B s b i) a := by
  have h : Disk.t (plane a.2.1) < 2 := hx.1
  have ne : 2*(2-Disk.t (plane a.2.1)) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_pos.mpr h).ne'
  have e : ContDiffAt ℝ ω (fun b : State => circle (plane b.2.1) (vel b.2.2)) a := by
    unfold circle Disk.t Disk.r plane sector bundle vel
    fun_prop (disch := exact ne)
  have f : ContDiffAt ℝ ω (fun b : State => Disk.norm2 (vel b.2.2)/2) a := by
    unfold Disk.norm2 vel; fun_prop
  unfold B N
  by_cases hs : s=1
  · fin_cases i <;> simp [hs] <;> assumption
  fin_cases i <;> simp [hs] <;> assumption

theorem sH (ht : 0<T p a) (i : Fin 2) :
    ContDiffAt ℝ ω (fun b => H p b i) a := by
  have d' : ContDiffAt ℝ ω (fun b => p.gradient (T p b) i) a := by
    have h := sT p (a:=a)
    have ha : ContDiffAt ℝ ω (fun b => p.A₀ (T p b)) a := by unfold Horizon.A₀; fun_prop
    have hb : ContDiffAt ℝ ω (fun b => p.B₀ (T p b)) a := by unfold Horizon.B₀; fun_prop
    fin_cases i <;> simp [Horizon.gradient]
    · exact contDiffAt_const.div (contDiffAt_const.mul ha) (mul_pos p.pA (p.pA₀ ht)).ne'
    exact contDiffAt_const.div (contDiffAt_const.mul hb) (mul_pos p.pB (p.pB₀ ht)).ne'
  change ContDiffAt ℝ ω (fun b => L p b*v b.2.2*p.gradient (T p b) i) a
  exact ((sL p).mul (by fun_prop)).mul d'

def mixed' (s : ℝ) (a : State) := mixed p (moved (X s a) (d.F s a) (H p a))
def block' (s : ℝ) (a : State) :=
  block p (X s a) (T p a) (Y s a) (boosted (X s a) (d.F s a) (B s a) (H p a))

theorem sMixed (s : ℝ) (ht : 0<T p a) : ContDiffAt ℝ ω (d.mixed' s) a := by
  have hC := p.pC.ne'
  have hD := p.pD.ne'
  have h := sX (s:=s) (a:=a)
  have h₁ := sH ht 0
  have h₂ := sH ht 1
  have f₁ := d.sF s 0 (a:=a)
  have f₂ := d.sF s 1 (a:=a)
  unfold mixed' mixed
  simp only [moved,first,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,z,y]
  fun_prop (disch := assumption)

theorem closed (hs : s^2=1) (hx : a.2.1 ∈ dom) : X s a ∈ I :=
  Disk.maps hs (show Disk.t (plane a.2.1) ∈ Disk.segment from ⟨Disk.tt _,hx.1.le⟩)

theorem sBlock (hs : s^2=1) (hx : a.2.1 ∈ dom) (ht : 0<T p a) :
    ContDiffAt ℝ ω (d.block' s) a := by
  have hC := p.pC.ne'
  have hD := p.pD.ne'
  have hw : 0 < p.W (X s a) := by
    rw [p.Weq]
    exact div_pos (p.pΔ (closed hs hx)) (mul_pos p.pC p.pD)
  have ne := (mul_pos (mul_pos (show (0:ℝ) < 16 by norm_num) hw) (p.pf₀ ht)).ne'
  have h := sX (s:=s) (a:=a)
  have k := sY (s:=s) (a:=a)
  have t := sT p (a:=a)
  have w : ContDiffAt ℝ ω (fun b => p.W (X s b)) a := by
    unfold Horizon.W z y
    fun_prop (disch := assumption)
  have h₁ := sH ht 0
  have h₂ := sH ht 1
  have f₁ := d.sF s 0 (a:=a)
  have f₂ := d.sF s 1 (a:=a)
  have b₁ := sB s hx 0
  have b₂ := sB s hx 1
  have iv : ContDiffAt ℝ ω (fun b => 16*p.W (X s b)*p.f₀ (T p b)) a := by
    unfold Horizon.f₀; fun_prop
  unfold block' block
  simp only [boosted,Matrix.cons_val_zero,Matrix.cons_val_one,z,y,Horizon.A₀,Horizon.B₀]
  fun_prop (disch := assumption)

theorem analytic (hs : s^2=1) (hx : a.2.1 ∈ dom) (ht : 0<T p a) :
    AnalyticAt ℝ (d.disk s) a := by
  have hi := closed hs hx
  have hu := (p.pU₀ hi ht).ne'
  have hA := (p.pA₀ ht).ne'
  have hB := (p.pB₀ ht).ne'
  have hab := mul_ne_zero hA hB
  have hF := (p.pf₀ ht).ne'
  have hc := p.pc.ne'
  have h := sT p (a:=a)
  have k := sL p (a:=a)
  have q := sX (s:=s) (a:=a)
  have ha : ContDiffAt ℝ ω (fun b => p.A₀ (T p b)) a := by unfold Horizon.A₀; fun_prop
  have hb : ContDiffAt ℝ ω (fun b => p.B₀ (T p b)) a := by unfold Horizon.B₀; fun_prop
  have hf : ContDiffAt ℝ ω (fun b => p.f₀ (T p b)) a := by unfold Horizon.f₀; fun_prop
  have hz : ContDiffAt ℝ ω (fun w => z (X s w)) a := by unfold z; fun_prop
  have hy : ContDiffAt ℝ ω (fun w => y (X s w)) a := by unfold y; fun_prop
  have u : ContDiffAt ℝ ω (fun w => p.U₀ (X s w) (T p w)) a := by unfold Horizon.U₀; fun_prop
  have f : ContDiffAt ℝ ω (fun w => p.F (X s w) (T p w)) a := by
    unfold Horizon.F
    fun_prop (disch := assumption)
  have e : ContDiffAt ℝ ω (fun w => p.E₀ (T p w)) a := by unfold Horizon.E₀; fun_prop
  have i : ContDiffAt ℝ ω (fun w => p.χ (X s w) (T p w)) a := by
    unfold Horizon.χ
    fun_prop (disch := assumption)
  have j := d.sMixed s ht
  have l := d.sBlock hs hx ht
  apply ContDiffAt.analyticAt
  change ContDiffAt ℝ ω (fun w => -p.Λ*(
    p.F (X s w) (T p w)*(w.1*(r w.2.2/p.c))^2+d.block' s w+
      p.mass/p.U₀ (X s w) (T p w)*(p.F (X s w) (T p w)*(w.1*(r w.2.2/p.c))-d.mixed' s w)^2+
      2*(p.mass/p.U₀ (X s w) (T p w))*p.χ (X s w) (T p w)*p.F (X s w) (T p w)*v w.2.2*(r w.2.2/p.c)-
      (L p w)^2*(p.E₀ (T p w)/(p.A₀ (T p w)*p.B₀ (T p w)))*
        (p.χ (X s w) (T p w)*(v w.2.2)^2-2*v w.2.2*w.1*d.mixed' s w))) a
  fun_prop (disch := assumption)

#print axioms sBlock
#print axioms analytic
end PC3461.Kerr.Signs
end
