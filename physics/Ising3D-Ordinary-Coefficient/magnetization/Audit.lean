import Magnetization

/-!
Check every declaration in the imported project, including private lemmas.
Dependencies introduced by the model and Mathlib are followed transitively.
-/
open Lean
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for entry in ← (System.FilePath.mk "Magnetization").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Invalid Lean file"
      let m := Name.str `Magnetization stem
      unless env.header.moduleNames.contains m do
        throwError "Missing import for {m}"
  let mut files : Nat := 0
  let mut decls : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Magnetization).isPrefixOf m then
      files := files + 1
      for name in env.header.moduleData[i]!.constNames do
        decls := decls + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name} from {m}"
  if decls == 0 then throwError "Empty import"
  logInfo m!"Checked {decls} declarations in {files} project modules."


#print axioms Magnetization.main_theorem
#print axioms Magnetization.spontaneous_magnetization
#print axioms Magnetization.spontaneous_magnetization_counting
#print axioms Magnetization.field_response_estimate
#print axioms Magnetization.Certificate.cubic_disk
#print axioms Magnetization.Separation.separation

/- Verify that the main result actually uses the current and Fourier
proofs. Inspect proof bodies, including private lemmas, in this project.
Definitions and imported axioms are checked separately above. -/
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    if (`Magnetization).isPrefixOf env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        project := project.insert n
  let mut pending := #[``Magnetization.main_theorem]
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c := env.find? n | throwError "Missing declaration {n}"
    if let some e := c.value? (allowOpaque := true) then
      for d in e.getUsedConstants do
        if project.contains d then pending := pending.push d
  let required := #[
    ``Magnetization.AppendixA.uniform_response,
    ``Magnetization.RC.switch_ghost,
    ``Magnetization.RC.covariance,
    ``Magnetization.RC.unit_mass_exact,
    ``Magnetization.RC.mass_bound,
    ``Magnetization.RC.torus_chi,
    ``Magnetization.RC.D_eq_miss,
    ``Magnetization.TwoCopy.bound,
    ``Magnetization.Fourier.infrared,
    ``Magnetization.Fourier.lap_solve,
    ``Magnetization.Fourier.green_embed,
    ``Magnetization.Fourier.mesh_limit,
    ``Magnetization.Fourier.D_decay,
    ``Magnetization.Fourier.constant_mode]
  for n in required do
    unless visited.contains n do throwError "Main proof no longer reaches {n}"
  for n in #[``Magnetization.current_torus, ``Magnetization.limiting_susceptibility,
             ``Magnetization.response_upper] do
    if visited.contains n then throwError "Main proof uses alternative route via {n}"
  logInfo m!"Main proof reaches all {required.size} Appendix A checkpoints."

#print axioms Magnetization.AppendixA.response_estimate
#print axioms Magnetization.RC.covariance
#print axioms Magnetization.RC.torus_test_green
#print axioms Magnetization.Fourier.green_tendsto
#print axioms Magnetization.Fourier.infrared_limit
#print axioms Magnetization.Fourier.D_decay
