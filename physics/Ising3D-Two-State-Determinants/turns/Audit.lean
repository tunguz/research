import Turns

/-!
Check every declaration in the imported project, including private lemmas.
Dependencies introduced by the model and Mathlib are followed transitively.
-/
open Lean
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for entry in ← (System.FilePath.mk "Turns").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Invalid Lean file"
      let m := Name.str `Turns stem
      unless env.header.moduleNames.contains m do
        throwError "Missing import for {m}"
  let mut files : Nat := 0
  let mut decls : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Turns).isPrefixOf m then
      files := files + 1
      for name in env.header.moduleData[i]!.constNames do
        decls := decls + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name} from {m}"
  if decls == 0 then throwError "Empty import"
  logInfo m!"Checked {decls} declarations in {files} project modules."


#print axioms Turns.common_iff
#print axioms Turns.numberField_iff
#print axioms Turns.Pressure.tendsto_boxCoeff
#print axioms Turns.Pressure.coeff_twenty
#print axioms Turns.Pressure.exp_mod_three_le_twenty_nine
#print axioms Turns.Rational.identity_multiplier
#print axioms Turns.Rational.finite_jet
#print axioms Turns.Walk.IsingIdentity.two_circuits
#print axioms Turns.Reciprocal.no_fit12
#print axioms Turns.Reciprocal.no_quarter_fit10
#print axioms Turns.Reciprocal.exists_free_fit
#print axioms Turns.Reciprocal.exists_quarter_fit
#print axioms Turns.Axis.adjugate18
#print axioms Turns.Axis.scalar18
#print axioms Turns.Lift.pressure74_smooth
#print axioms Turns.Lift.pressure74_nullity
#print axioms Turns.Lift.pressure74_local
#print axioms Turns.Lift.pressure_dominant148
#print axioms Turns.Lift.pressure_generic_rank148
#print axioms Turns.Lift.pressure_rank_bound
#print axioms Turns.Decay.principal_eq_zero
#print axioms Turns.Leading.no_identity_of_decay
#print axioms Turns.Axis.triangular18
#print axioms Turns.common_finite_iff
#print axioms Turns.common_of_certificates
#print axioms Turns.Lift.near_quarter
#print axioms Turns.Lift.false_fits_near_quarter
#print axioms Turns.Lift.rational_false_fits
#print axioms Turns.Lift.cutoff_lower_bound

#print axioms Turns.SpinCertSharp.fit_iff
#print axioms Turns.SpinCertSharp.no_spin_case
#print axioms Turns.Precision.one_active_full
#print axioms Turns.CycleResidue.no_complex
#print axioms Turns.CycleResidue.finite
#print axioms Turns.common_uniform_iff
#print axioms Turns.moments_uniform_of_match
#print axioms Turns.common_finite_no_uniform
#print axioms Turns.Pressure.z_twenty_two
#print axioms Turns.Pressure.z_thirty
#print axioms Turns.Reversal.Poles.decoded
#print axioms Turns.Reversal.Poles.Finite.rooted_archive
#print axioms Turns.Reversal.Conv.archive_primary
#print axioms Turns.Reversal.Poles.certified_primary
#print axioms Turns.Reversal.Poles.radical_checked
#print axioms Turns.Reversal.Poles.Normalized.fourth_small
#print axioms Turns.Reversal.Poles.Normalized.at_zero_reversal
#print axioms Turns.Reversal.no_backtracking
#print axioms Turns.Reversal.no_backtracking_finite
#print axioms Turns.ReversalFirst.to_shared
#print axioms Turns.Reversal.Shared.shortTables
#print axioms Turns.Reversal.Poles.no_first
#print axioms Turns.Reversal.Poles.Normalized.repeat_reduction
#print axioms Turns.ReversalMoment.third_complete
#print axioms Turns.Reversal.Poles.uniform_iff_repeated
#print axioms Turns.common_iff_repeated
#print axioms Turns.common_finite_iff_repeated
#print axioms Turns.ReversalMixed.analyticInput
#print axioms Turns.ReversalMixed.exclude
#print axioms Turns.Reversal.identity_jordan
#print axioms Turns.Reversal.necessary_finite
#print axioms Turns.uniform_iff_straight
#print axioms Turns.Reversal.Straight.First.Face.pattern
#print axioms Turns.Reversal.Straight.Infinity.Jet.Stable.growth
#print axioms Turns.Reversal.Straight.Infinity.Jet.Stable.signs
#print axioms Turns.Reversal.Straight.Taylor.Identities.finite
#print axioms Turns.CommonFinite.sharp
#print axioms Turns.CommonFinite.discrepancy
#print axioms Turns.Reversal.Straight.Infinity.Jet.phys
#print axioms Turns.Reversal.Straight.Infinity.Jet.stable_F_at
#print axioms Turns.Reversal.Straight.Infinity.Jet.stable_F
#print axioms Turns.Reversal.Straight.Flux.den_vanish
#print axioms Turns.Reversal.Straight.Infinity.Jet.Stable.of_observations
#print axioms Turns.Reversal.Straight.Mark.Frozen.rawFaces
#print axioms Turns.Reversal.Straight.Infinity.Stable.faces
#print axioms Turns.Reversal.Straight.Taylor.Identities.quarter
#print axioms Turns.Reversal.Straight.Flux.old_read
#print axioms Turns.Reversal.Straight.Flux.marked_read
#print axioms Turns.Reversal.Straight.Flux.old_close_marked
#print axioms Turns.Reversal.Straight.Infinity.Jet.Stable.stable
#print axioms Turns.Reversal.Straight.Infinity.Jet.Stable.at_degree
#print axioms Turns.Reversal.Straight.Taylor.identities
#print axioms Turns.no_repeated
#print axioms Turns.common_finite
#print axioms Turns.no_uniform
#print axioms Turns.quarter_excluded
#print axioms Turns.no_uniform_match
#print axioms Turns.no_common
#print axioms Turns.common_discrepancy
#print axioms Turns.common_cutoff
#print axioms Turns.Reversal.Straight.excluded

/- Trace project dependencies in the actual proof terms. Check that all
three roots use the prime-three arguments, that the fixed multiplier does
not need rationality, and that only the common-action theorem needs the
spinor and cyclic exclusions. This supplements the axiom audit above. -/
run_cmd do
  let env ← getEnv
  let path (n : Name) : Id NameSet := do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while !todo.isEmpty do
      let k := todo.head!
      todo := todo.tail!
      if seen.contains k then continue
      let some i := env.getModuleIdxFor? k | continue
      if !(`Turns).isPrefixOf env.header.moduleNames[i.toNat]! then continue
      seen := seen.insert k
      let some ci := env.find? k | continue
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    return seen
  for root in [``Turns.quarter_excluded, ``Turns.no_uniform, ``Turns.no_common] do
    let deps := path root
    let rational := root != ``Turns.quarter_excluded
    let common := root == ``Turns.no_common
    for name in [``Turns.Rational.identity_multiplier,``Turns.Rational.multiplier_numberField,
        ``Turns.Reversal.Shared.shortTables,
        ``Turns.Reversal.Straight.Flux.old_read, ``Turns.Reversal.Straight.Flux.marked_read,
        ``Turns.Reversal.Straight.Flux.old_close_marked,
        ``Turns.Reversal.Poles.no_first, ``Turns.ReversalMoment.third_complete,
        ``Turns.ReversalMixed.exclude, ``Turns.Reversal.Straight.Infinity.Jet.Stable.stable,
        ``Turns.Reversal.Straight.Mark.Projection.row_stable_d,
        ``Turns.Reversal.Straight.Taylor.identities,``Turns.SpinCertSharp.no_spin_case,
        ``Turns.CycleResidue.exclusion] do
      let required :=
        if name == ``Turns.Rational.identity_multiplier ||
          name == ``Turns.Rational.multiplier_numberField then rational
        else if name == ``Turns.SpinCertSharp.no_spin_case ||
          name == ``Turns.CycleResidue.exclusion then common
        else true
      unless deps.contains name == required do
        throwError "Unexpected dependency status of {name} in {root}"
    logInfo m!"Proof route checked for {root} ({deps.size} project declarations)."
