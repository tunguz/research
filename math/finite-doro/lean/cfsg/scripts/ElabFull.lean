import Lean

/-!
Elaborate the original scripts/Full.lean on top of the normal Lake build.

The local library still uses pre-module imports. Loading those first allows
ordinary public imports for the modular CFSG roots without asking Lean for
the private declarations of every CFSG dependency. After the header, Lean
parses and elaborates all commands, including the six #print axioms checks.
-/

open Lean Elab

private def upstream := #[
  (`CFSG.Statement, `CFSG.classification_finite_simple_groups),
  (`CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo,
   `CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds)]

private def results := #[
  (`Doro.Imported.liebeck_of_full_cfsg, `Doro.LiebeckRecognition),
  (`Doro.Imported.hall_of_full_cfsg, `Doro.HallLiebeckRecognition),
  (`Doro.Imported.q0_of_full_cfsg, `Doro.Q0),
  (`Doro.Imported.finiteDoro_of_full_cfsg, `Doro.FiniteDoro)]

private def audit : CoreM Unit := do
  let env ← getEnv
  for (mod, n) in upstream do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless env.header.modules[i.toNat]!.module == mod do throwError "unexpected source for {n}"
  for (n, ty) in results do
    let some (.thmInfo v) := env.find? n | throwError "missing theorem {n}"
    unless v.type == mkConst ty && (env.getModuleIdxFor? n).isNone do
      throwError "expected a new proof of {ty} with no additional arguments"
  for n in (upstream.map Prod.snd ++ results.map Prod.fst) do
    for ax in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

/-- As in Lean's frontend, initializers run for the imported environment. -/
unsafe def main : IO Unit := do
  let source := "scripts/Full.lean"
  let ctx := Parser.mkInputContext (← IO.FS.readFile source) source
  let (header, parser, msgs) ← Parser.parseHeader ctx
  let setup ← ModuleSetup.load ".lake/verification/Full.setup.json"
  let imports := headerToImports header
  let base := imports.filter fun i => !(`CFSG).isPrefixOf i.module
  let roots := imports.filter fun i => (`CFSG).isPrefixOf i.module
  unless roots.map (·.module) == upstream.map Prod.fst && base.any (·.module == `DoroIntegration) do
    throw <| IO.userError "unexpected imports in Full.lean"
  for i in roots do
    let some arts := setup.importArts.find? i.module | throw <| IO.userError s!"missing {i.module}"
    let path := i.module.toString.replace "." "/"
    let file := s!".lake/verification/rebuilt/{path}.olean"
    unless arts.oleanParts false == #[← IO.FS.realPath file] do
      throw <| IO.userError s!"expected rebuilt {file}"
  let opts := ({} : Options).setBool `Elab.async false
  enableInitializersExecution
  let env ← withImporting do
    let (_, s) ← (importModulesCore base).run
    let (_, s) ← (importModulesCore roots (globalLevel := .exported) (arts := setup.importArts)
        (isExported := false)).run s
    finalizeImport s imports opts 0 (leakEnv := true) (loadExts := true)
  IO.println s!"Loaded {env.header.modules.size} modules"
  let state ← IO.processCommands ctx parser (Command.mkState (env.setMainModule `Full) msgs opts)
  let messages := state.commandState.messages
  for msg in messages.toList do IO.println (← msg.toString)
  if messages.hasErrors then throw <| IO.userError "Full.lean failed"
  discard <| audit.toIO {fileName := source, fileMap := ctx.fileMap} {env := state.commandState.env}
  IO.println "Checked both upstream proofs and all four conclusions in Full.lean."
