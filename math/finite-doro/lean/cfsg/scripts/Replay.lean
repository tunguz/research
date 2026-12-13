import LeanChecker

/-! Run the bundled checker's replay for exactly one named module in this process. -/
#eval show IO Unit from do
  let some target ← IO.getEnv "DORO_REPLAY_MODULE" | throw <| IO.userError "Missing module"
  replayFromImports target.toName
  IO.println s!"replayed {target}"
