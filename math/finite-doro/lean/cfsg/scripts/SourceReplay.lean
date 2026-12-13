import Lean.Replay

/-!
Batch kernel replay for the Lean 4.36 CFSG build. Use source-replay.py.
Like LeanChecker.replayFromImports, read the *last* module data part. A
module-system library must have both its .server and .private parts. Its
exported declarations alone generally do not include the theorem proofs.

The base environment contains only modules outside the batch. Within a
batch the only way a new declaration enters the kernel is by replay.
-/

open Lean

namespace SourceReplay

def emit (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def readTarget (n : Name) : IO System.FilePath := do
  let file ← findOLean n
  unless ← file.pathExists do throw <| IO.userError s!"missing {n} at {file}"
  IO.FS.realPath file

/-- Plan using actual import headers, without interpreting any imported code. -/
def plan (targets : Array Name) : IO Unit := do
  let selected := Std.HashSet.ofArray targets
  for n in targets do
    let f ← readTarget n
    let (data, _) ← readModuleData f
    let deps := data.imports.filter fun i => selected.contains i.module
    let list := deps.toList.map (·.module.toString false)
    IO.println <| String.intercalate "\t" ("PLAN" :: n.toString false :: f.toString ::
      (if data.isModule then "module" else "regular") :: list)

/-- Load private data once, with the same allocation lifetime as the worker. -/
def fullData (n : Name) (root? : Option String) : IO ModuleData := do
  let file ← readTarget n
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let mut paths := #[file]
  if ← server.pathExists then paths := paths.push server
  if ← priv.pathExists then paths := paths.push priv
  if let some root := root? then
    for p in paths do
      let real ← IO.FS.realPath p
      unless real.toString.startsWith root do
        throw <| IO.userError s!"target {n} resolved outside the source tree: {real}"
  let parts ← readModuleDataParts paths
  let some (pub, _) := parts[0]? | throw <| IO.userError s!"empty artifact for {n}"
  let expected := if pub.isModule then 3 else 1
  unless parts.size == expected && paths.size == expected do
    throw <| IO.userError s!"missing or inconsistent private data for {n}"
  let some (data, _) := parts.back? | throw <| IO.userError s!"no data for {n}"
  unless data.constNames.size == data.constants.size do
    throw <| IO.userError s!"bad declaration count in {n}"
  return data

/-- Trace a conclusion directly through kernel expressions. Do not use the
exported #print axioms summaries. The optional target must exist. -/
def audit (env : Kernel.Environment) (root : Name) : IO Unit := do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"missing {n} in dependencies of {root}"
    if ci.isAxiom then axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  emit s!"AUDIT\t{root}\t{seen.size}\t{axioms.toArray}"
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax} in {root}"

/-- Compute the data needed for ordinary Lean 4.36 module-system imports.
This part runs in its own process so planning maps are released before replay.
The selected modules are always checked on their full private declarations.
An external module needs its private data only along 'import all' edges
starting directly from a selected module or another such private import. -/
def interfaces (targets : Array Name) : IO Unit := do
  let batch := Std.HashSet.ofArray targets
  let mut todo : Array (Name × Bool) := #[]
  for n in targets do
    let (d, _) ← readModuleData (← readTarget n)
    unless d.isModule do throw <| IO.userError s!"--public-base needs a modular target: {n}"
    for i in d.imports do
      unless batch.contains i.module do todo := todo.push (i.module, i.importAll)
  let mut seen : Std.HashMap Name (Array Import × Bool) := {}
  while !todo.isEmpty do
    let (n, full) := todo.back!
    todo := todo.pop
    if batch.contains n then
      throw <| IO.userError s!"external import includes replay target {n}"
    let deps ← if let some (deps, wasFull) := seen[n]? then do
      if wasFull || !full then continue
      pure deps
    else do
      let (d, _) ← readModuleData (← readTarget n)
      unless d.isModule do throw <| IO.userError s!"expected a modular import: {n}"
      pure d.imports
    seen := seen.insert n (deps, full)
    for i in deps do
      if full || i.isExported then todo := todo.push (i.module, full && i.importAll)
  for (n, _, full) in seen do
    IO.println <| (if full then "ALL" else "PUB") ++ "\t" ++ n.toString false
  emit s!"INTERFACES\t{seen.size}"

/-- Load only the external interfaces requested by the import graph. Some
exported theorem declarations omit proofs. This mode verifies target terms
relative to these interfaces and does not audit transitive axioms. -/
def publicBase (imports : Array Import) (path : System.FilePath) : IO Environment := do
  let mut arts : NameMap ImportArtifacts := {}
  let mut full : Std.HashSet Name := {}
  for line in ← IO.FS.lines path do
    let [level, name] := line.splitOn "\t" | throw <| IO.userError "bad artifact entry"
    let n := name.toName
    let f ← readTarget n
    let mut parts := #[f]
    if level == "ALL" then
      full := full.insert n
      parts := parts.push (OLeanLevel.server.adjustFileName f)
      parts := parts.push (OLeanLevel.private.adjustFileName f)
    else unless level == "PUB" do throw <| IO.userError s!"bad import level for {n}"
    arts := arts.insert n (.ofArrays #[parts])
  -- Lean's data-only traversal ignores imports that require exclusively IR.
  -- No extension initializers, tactics or interpreter code are needed.
  let base ← withImporting do
    let (_, s) ← (importModulesCore imports (globalLevel := .exported) (arts := arts)
      (isExported := false) (loadIRSig := true)).run
    finalizeImport s imports {} 0 (leakEnv := false) (loadExts := false) (loadIRSig := true)
  unless base.header.modules.size == arts.size do
    throw <| IO.userError "Lean's external import count differs from the plan"
  for dep in base.header.modules do
    unless arts.contains dep.module && dep.importAll == full.contains dep.module do
      throw <| IO.userError s!"import level differs from the plan for {dep.module}"
  return base

/-- No member of the batch may enter the trusted import environment, even
transitively via a module outside the batch. Earlier members were replayed. -/
def run (targets : Array Name) (checks : List String) (root? : Option String := none)
    (interfaces? : Option System.FilePath := none) : IO Unit := do
  let batch := Std.HashSet.ofArray targets
  let mut seen : Std.HashSet Name := {}
  let mut deps : Std.HashMap Name Bool := {}
  let mut loaded := #[]
  for n in targets do
    let d ← fullData n root?
    if interfaces?.isSome && !d.isModule then throw <| IO.userError s!"not a module: {n}"
    for dep in d.imports do
      if batch.contains dep.module then
        unless seen.contains dep.module do
          throw <| IO.userError s!"out of order: {n} imports {dep.module}"
      else deps := deps.insert dep.module (dep.importAll || deps.getD dep.module false)
    loaded := loaded.push d
    seen := seen.insert n
  let imports := deps.toArray.map fun (n, all) => ({module := n, importAll := all} : Import)
  let base ← if let some path := interfaces? then publicBase imports path
    else importModules imports {} (trustLevel := 0) (loadExts := false)
  for dep in base.header.modules do
    if batch.contains dep.module then
      throw <| IO.userError s!"external import includes replay target {dep.module}"
  emit s!"BASE\t{base.header.modules.size}"
  if let some root := root? then
    let lean := (← IO.FS.realPath (← getLibDir (← findSysroot))).toString ++ "/"
    let mut counts : Std.HashMap Name Nat := {}
    for dep in base.header.modules do
      let ns := dep.module.getRoot
      counts := counts.insert ns (counts.getD ns 0 + 1)
    let mut sourceParts := 0
    let mut coreParts := 0
    for region in base.header.regions do
      let p ← IO.FS.realPath region.filePath
      if p.toString.startsWith lean then coreParts := coreParts + 1
      else if p.toString.startsWith root then sourceParts := sourceParts + 1
      else throw <| IO.userError s!"external artifact outside source tree and Lean: {p}"
    let fields := (counts.toArray.qsort fun a b => Name.lt a.1 b.1).toList.map
      fun (n, size) => s!"{n}={size}"
    emit <| String.intercalate "\t" ("ORIGIN" :: s!"{sourceParts}" :: s!"{coreParts}" :: fields)
  let mut kernel := base.toKernelEnv
  for mod in targets, data in loaded do
    let mut cs : Std.HashMap Name ConstantInfo := .emptyWithCapacity data.constants.size
    let mut skipped := 0
    let mut thms := 0
    let mut duplicates := 0
    let mut erased : Array Name := #[]
    let mut axs := 0
    for n in data.constNames, ci in data.constants do
      unless n == ci.name && !cs.contains n do
        throw <| IO.userError s!"invalid or duplicate entry {n} in {mod}"
      cs := cs.insert n ci
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      else if ci.isAxiom then axs := axs + 1
      else if ci.isTheorem then
        thms := thms + 1
        -- The stock replay routine accepts duplicate generated theorems by
        -- signature. Check their bodies as well, under fresh names below.
        if let some old := kernel.find? n then
          duplicates := duplicates + 1
          -- In public interfaces the kernel sees an exported theorem as an
          -- axiom. An independently generated theorem may have the same
          -- name. Retain the interface only for an identical signature,
          -- and check the target body under a fresh name below.
          if interfaces?.isSome && old.isAxiom then
            unless old.type == ci.type && old.levelParams == ci.levelParams do
              throw <| IO.userError s!"incompatible interface for duplicate {n} in {mod}"
            erased := erased.push n
    try
      let before := kernel
      kernel ← kernel.replay (erased.foldl (fun acc n => acc.erase n) cs)
      if duplicates > 0 then
        for ci in data.constants do
          if let .thmInfo th := ci then
            if (before.find? ci.name).isSome then
              let fresh := Name.str (.str mod "_recheck") ci.name.toString
              let dec := Declaration.thmDecl {th with name := fresh}
              if let .error e := kernel.addDeclCore 0 0 dec none then
                throw <| IO.userError s!"invalid duplicate {ci.name}: {← (e.toMessageData {}).toString}"
      for ci in data.constants do
        unless ci.isUnsafe || ci.isPartial do
          unless (kernel.find? ci.name).isSome do
            throw <| IO.userError s!"missing after replay: {ci.name}"
    catch e => throw <| IO.userError s!"kernel replay failed in {mod}: {e}"
    emit s!"OK\t{mod.toString false}\t{cs.size}\t{thms}\t{axs}\t{skipped}\t{duplicates}"
  for n in checks do
    let name := n.toName
    unless (base.toKernelEnv.find? name).isNone do
      throw <| IO.userError s!"audit target {name} was trusted instead of replayed"
    audit kernel name
  emit s!"DONE\t{targets.size}"

end SourceReplay

def main (args : List String) : IO Unit := do
  let mode :: path :: checks := args | throw <| IO.userError "use scripts/source-replay.py"
  let names := (← IO.FS.lines path).map String.toName
  if names.isEmpty || (Std.HashSet.ofArray names).size != names.size then
    throw <| IO.userError "empty batch or duplicate name"
  match mode with
  | "plan" => SourceReplay.plan names
  | "interfaces" => SourceReplay.interfaces names
  | "public-base" =>
    let [table, root] := checks | throw <| IO.userError "expected interface table and source tree"
    let r ← if root.isEmpty then pure none else pure (some ((← IO.FS.realPath root).toString ++ "/"))
    SourceReplay.run names [] r (some table)
  | "run" => SourceReplay.run names checks
  | "checked" =>
    let root :: checks := checks | throw <| IO.userError "missing source tree"
    SourceReplay.run names checks (some ((← IO.FS.realPath root).toString ++ "/"))
  | _ => throw <| IO.userError s!"invalid worker mode {mode}"
