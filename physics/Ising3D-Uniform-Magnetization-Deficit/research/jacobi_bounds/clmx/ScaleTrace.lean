import Lean
import Lean.Util.FoldConsts

/-! Check the actual transitive proof dependencies of the scaling-limit corollary and its finite-volume inputs. -/
open Lean

private def essential : List (Name × Name) :=
  [(`Ising3D.scaling_limit_deficit, `ScaleLimit),
   (`Ising3D.Per.scale_log, `ScaleLog),
   (`Ising3D.Per.scale_normal, `ScaleNormal),
   (`Ising3D.Per.scale_limit, `ScaleNormal),
   (`Ising3D.Per.scale_bulk_slope, `ScaleSlopes),
   (`Ising3D.Per.scale_periodic_slope, `ScaleSlopes),
   (`Ising3D.Per.scale_comparison, `ScaleEstimate),
   (`Ising3D.Per.scale_pressure, `ScaleEstimate),
   (`Ising3D.Per.scale_tail, `ScaleTail),
   (`Ising3D.Per.scale_integral, `ScaleIntegral),
   (`Ising3D.uniform_magnetization_deficit, `UniformDeficit),
   (`Ising3D.Per.quad_moments, `DefMoments),
   (`Ising3D.Per.Good.exp, `DefCone),
   (`Ising3D.Per.good_linear, `DefConvex),
   (`Ising3D.Per.q_partition, `DefEnergy),
   (`Ising3D.Per.qEnergy_good, `DefEnergyGood),
   (`Ising3D.Per.qSum_good, `DefEnergyGood),
   (`Ising3D.Per.tot_Z, `DefBase),
   (`Ising3D.Per.chi_eq, `DefBase),
   (`Ising3D.Per.lift_linear, `DefCross),
   (`Ising3D.Per.dyadic_deficit, `DefDyad),
   (`Ising3D.Per.mean_le_chi, `DefGHS),
   (`Ising3D.Per.chi_bound, `DefChi),
   (`Ising3D.Per.sus_double, `DefSus),
   (`Ising3D.Per.periodicMean_le_bulk, `DefPoint),
   (`Ising3D.Per.pointwise_deficit, `DefPoint),
   (`Ising3D.Per.integrated_deficit, `DefIntegral),
   (`Ising3D.Per.deficit_profile, `DefProfile),
   (`Ising3D.Per.deficit_window, `DefWindow),
   (`Ising3D.Per.uniform, `PerUniform),
   (`Ising3D.Per.bulk_tangent, `PerMean),
   (`Ising3D.Per.tendsto_periodicMean, `PerMean),
   (`Ising3D.Per.periodicMean, `PerMean),
   (`IsingI.Shell.mean_le_row, `IsingI.Shell.Budget),
   (`IsingI.Magnetic.hasDerivAt_mean, `IsingI.Magnetic.Derivative),
   (`Ising3D.periodic_pressure_uniform, `PeriodicPressure),
   (`Ising3D.Per.jointZ_sum, `MagFactor),
   (`Ising3D.Per.jointZ_four, `MagFour),
   (`Ising3D.Per.lift_ratio, `MagLift),
   (`Ising3D.Per.dyadic_mono, `MagDyad),
   (`Ising3D.Per.excess_mono, `MagLimit),
   (`Ising3D.Per.scaled_bulk, `MagBulk),
   (`Ising3D.Per.bulk_probe, `MagProbe),
   (`Ising3D.Per.pressure, `PerBase),
   (`Ising3D.Per.free_limit, `PerFree),
   (`Ising3D.Per.pressure_double_le, `PerDouble),
   (`Ising3D.Per.lift_le, `PerLift),
   (`Ising3D.Per.high, `PerHigh),
   (`Ising3D.magnetic_regular_variation, `RegularVariation),
   (`Ising3D.rv_of_samples, `RVScalar),
   (`Ising3D.rv_calibration, `RVCalibration),
   (`Ising3D.rv_norm_pos, `RVPos),
   (`Ising3D.rv_buffer, `RVBuffer),
   (`Ising3D.tendsto_rvMean, `RVFinite),
   (`Ising3D.rv_gibbs, `RVFiniteGibbs),
   (`Ising3D.tendsto_tilted, `RVLap),
   (`IsingI.Magnetic.homogeneous, `IsingI.Magnetic.Thermodynamic),
   (`IsingI.Wall.J, `IsingI.Wall.Basic),
   (`UniqueCFT.Overlap.truncation_error, `UniqueCFT.Lattice.Overlap.Truncation),
   (`UniqueCFT.tendsto_fieldLaplace, `UniqueCFT.Field.MomentDeterminationMesh),
   (`UniqueCFT.TwoPoint.full_probe_over_axial, `UniqueCFT.Lattice.TwoPoint.Full),
   (`UniqueCFT.TwoPoint.full_spin_asymptotics, `UniqueCFT.Lattice.TwoPoint.Full),
   (`UniqueCFT.critical_state_nonempty, `UniqueCFT.Model.Reconstruction),
   (`QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.exists_unique_cft_limit,
      `UniqueCFT.Comparator.Unique)]

def main : IO Unit := do
  let sysroot ← getBuildDir
  initSearchPath sysroot (← getBuiltinSearchPath sysroot)
  let env := (← importModules #[{module := `ScaleLimit}] {} (level := .private)
    (loadExts := false)).toKernelEnv
  if env.header.moduleNames.contains
      `QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Challenge then
    throw <| IO.userError "Imported challenge module"
  if env.header.moduleNames.contains `ScaleStatement then
    throw <| IO.userError "Theorem imported the independent reference"
  let mut todo := [`Ising3D.scaling_limit_deficit]
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
    if ci.isAxiom && ![``propext,``Classical.choice,``Quot.sound].contains n then
      throw <| IO.userError s!"Unexpected axiom {n}"
    for k in ci.getUsedConstantsAsSet do todo := k :: todo
  for n in [`Ising3D.Per.strict_pressure, `Ising3D.magnetic_pressure_extensions,
            `Ising3D.Per.exponential_gap, `Ising3D.Per.positive_gap] do
    if seen.contains n then throw <| IO.userError s!"Unexpected dependence on {n}"
  IO.println s!"Checked {seen.size} transitive declarations without the prior pressure lower bounds or strict drop"
  for (n, src) in essential do
    unless seen.contains n do throw <| IO.userError s!"Missing proof dependency {n}"
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"Missing module for {n}"
    unless env.header.moduleNames[i]! == src do throw <| IO.userError s!"Wrong module for {n}"
    IO.println s!"Reached {n} from {src}"
  IO.println "Passed scaling-limit dependency checks"

