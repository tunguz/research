import CreatedCharts

/- The coefficients of dv dr and dv² descend to scalar functions
on the quotient. The punctured formulas extend to both singular
circles by continuity, independent of the chosen disk filling. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace PC3461.Created
open Global AdSGeometry
variable {n : ℕ} [NeZero n] {Λ s : ℝ} {M : Space} (q : (ZMod n)ˣ)
    {x : Pair.T} (D : Atlas.Filling M s) (ha : Twisted M) (hs : s^2=1)

theorem chart_radial (hs : s^2=1) (ψ : ℝ) (hx : x ∈ Pair.solid) :
    radialCoord q (Pair.project q s ψ x)=Disk.point s (Disk.t (Pair.plane x)) := by
  change coord (Disk.embed s ψ (group x))=Disk.point s (Disk.t (group x).1)
  have i : group x ∈ Disk.domain := hx
  rw [←Disk.point_embed hs _ 0 i,coord_point (Disk.maps hs ⟨Disk.tt _,i.1.le⟩)]

theorem on_puncture (p : 0 < Disk.t (Pair.plane x)) :
    (Pair.warp D.field x,Gaussian.potential D.field x) =
      (M.G (Disk.point s (Disk.t (Pair.plane x))),
       M.P (Disk.point s (Disk.t (Pair.plane x))) - M.G (Disk.point s (Disk.t (Pair.plane x)))) := by
  have e (R : ℝ) : Atlas.plane (0,R,x)=Pair.plane x := rfl
  simp [Pair.warp,Gaussian.potential,Atlas.Filling.field,e,p.ne',Disk.warped,Disk.rest,
    Disk.dx,Disk.shear,Disk.axisVel,Disk.angle,Disk.r,Disk.j,show Atlas.vel (1,1,0)=0 from rfl,
    show Atlas.vel T=0 from rfl,show r (0,0,x)=0 from rfl,show v (1,1,0)=1 from rfl,
    show r (1,1,0)=1 from rfl,show r (0,1,x)=1 from rfl,show v T=1 from rfl,show r T=0 from rfl]
  ring

include ha hs in
theorem coefficients (ψ : ℝ) (hx : x ∈ Pair.solid) :
    (Pair.warp D.field x,Gaussian.potential D.field x) =
      (M.G (radialCoord q (Pair.project q s ψ x)),
       M.P (radialCoord q (Pair.project q s ψ x)) - M.G (radialCoord q (Pair.project q s ψ x))) := by
  let Z (y : E) := radialCoord q (Atlas.project q s ψ y).2.2
  have a : ContinuousAt Z (Cone.inc x) :=
    (show Continuous (radialCoord q) from continuous_quot_lift _ coord_cont).continuousAt.comp
      ((Atlas.chart q s ψ).continuousAt hx).snd.snd
  have zi (y : E) : Z y ∈ I := valid q _
  have z : Tendsto Z (𝓝 (Cone.inc x)) (𝓝[I] Z (Cone.inc x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨a.tendsto,Eventually.of_forall zi⟩
  have u : ContinuousAt (fun y => M.G (Z y)) (Cone.inc x) :=
    (M.model.cg.continuousOn _ (zi _)).tendsto.comp z
  have v' : ContinuousAt (fun y => M.P (Z y)) (Cone.inc x) :=
    (M.model.cp.continuousOn _ (zi _)).tendsto.comp z
  have k : ContDiffAt ℝ ∞ (Gaussian.potential D.field) x :=
    (D.smooth ha hs (x:=(0,1,x)) hx T).comp (f:=fun y => (((0:ℝ),(1:ℝ),y),T)) x (by fun_prop)
  have tail : Tendsto Cone.tail (𝓝 (Cone.inc x)) (𝓝 x) := Cone.tail.continuous.tendsto _
  have l := (((Pair.warp_smooth D ha hs hx).continuousAt.tendsto.comp tail).prodMk_nhds
    (k.continuousAt.tendsto.comp tail))
  apply tendsto_nhds_unique_of_frequently_eq l (u.prodMk (v'.sub u)).tendsto
  apply ((Atlas.frequent ha ha (Homeomorph.refl (Spacetime q)) s ψ (x:=Cone.inc x) hx).and_eventually
    (Atlas.opened.eventually_mem hx)).mono
  rintro y ⟨⟨hy,_⟩,iy⟩
  have p := (Atlas.interior ha q hs ψ iy).mp hy
  change (Pair.warp D.field (Cone.tail y),Gaussian.potential D.field (Cone.tail y)) =
    (M.G (radialCoord q (Pair.project q s ψ (Cone.tail y))),
      M.P (radialCoord q (Pair.project q s ψ (Cone.tail y))) -
      M.G (radialCoord q (Pair.project q s ψ (Cone.tail y))))
  rw [chart_radial (x:=Cone.tail y) q hs ψ iy]
  exact on_puncture (x:=Cone.tail y) D p

include ha hs in
theorem formula (ψ : ℝ) (hx : x ∈ Pair.solid) :
    radius Λ M q (Pair.project q s ψ x) = -Λ/Pair.warp D.field x ∧
    potential Λ M q (Pair.project q s ψ x) = -Λ*Gaussian.F D.field x := by
  obtain ⟨e,h⟩ := Prod.mk.inj (coefficients q D ha hs ψ hx)
  simp only [radius,potential,Gaussian.F,e,h,and_self]

#print axioms formula
end PC3461.Created
end
