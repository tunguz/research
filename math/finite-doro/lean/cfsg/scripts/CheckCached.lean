module
import Lean
import all Lean.Util.CollectAxioms

/-!
Run `lake env lean --run scripts/CheckCached.lean` in the CFSG workspace.

The two upstream roots are loaded with their proof bodies. Their dependencies
use Lean's ordinary exported interfaces. This checks both root proofs again
and then checks the application of the catalogue theorem. It trusts imported
dependencies and their axiom summaries, as an ordinary incremental Lean build
does. It does not replay the entire CFSG library from the empty environment.
-/

open Lean

namespace CheckCached

def classificationModule := `CFSG.Statement
def sporadicModule := `CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo
def classification := `CFSG.classification_finite_simple_groups
def sporadic := `CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds
def catalogue := `Doro.Imported.finiteDoro_of_catalogue
def target := `Doro.FiniteDoro
def conclusion := `Doro.Imported.finiteDoro_of_full_cfsg

/-- Index files, without loading them. Lean's own import traversal determines
which ones to read, from the headers in the compiled modules. -/
partial def indexCache (dir : System.FilePath) (ns : Name)
    (files : NameMap ImportArtifacts) : IO (NameMap ImportArtifacts) := do
  let mut files := files
  for entry in ← dir.readDir do
    let p := entry.path
    if p.extension == some "olean" then
      let some stem := p.fileStem | throw <| IO.userError s!"invalid path {p}"
      let n := Name.str ns stem
      let mut parts := #[p]
      if n == classificationModule || n == sporadicModule then
        for ext in ["server", "private"] do
          let part := p.addExtension ext
          unless ← part.pathExists do throw <| IO.userError s!"missing {part}"
          parts := parts.push part
      files := files.insert n (.ofArrays #[parts])
    else if ← p.isDir then
      files ← indexCache p (Name.str ns entry.fileName) files
  return files

def load : IO Environment := do
  let root : System.FilePath := ".lake/verification/lib/lean"
  let mut files := {}
  for ns in ["CFSG", "Certificates", "TauCeti"] do
    if ← (root / ns).isDir then
      files ← indexCache (root / ns) (.str .anonymous ns) files
  for n in [classificationModule, sporadicModule] do
    unless files.contains n do throw <| IO.userError s!"missing {n} in {root}"
  let base : Array Import := #[{module := `DoroIntegration}]
  let roots : Array Import := #[{module := sporadicModule, importAll := true},
    {module := classificationModule, importAll := true}]
  withImporting do
    -- DoroIntegration is a non-module. Use normal, full imports for it and
    -- its dependencies, including the shared mathlib and TauCeti definitions.
    IO.println "Loading DoroIntegration"
    (← IO.getStdout).flush
    let (_, s) ← (importModulesCore base).run
    -- As in leanir, ignore the meta flag for dependency traversal. No IR is
    -- supplied by the cache, since no imported tactics or code will execute.
    IO.println "Loading the two CFSG roots and their dependencies"
    (← IO.getStdout).flush
    let (_, s) ← (importModulesCore roots (globalLevel := .exported) (arts := files)
      (isExported := false) (loadIRSig := true)).run s
    IO.println "Building the kernel environment"
    (← IO.getStdout).flush
    finalizeImport s (base ++ roots) {} 0 (leakEnv := false) (loadExts := false)
      (loadIRSig := true)

/-- Same binary search as Lean 4.36's `ExportedAxiomsState.find?`, directly
on module entries because we never run imported extension initializers. -/
def importedAxioms? (env : Environment) (n : Name) : Option (Array Name) := do
  let i ← env.getModuleIdxFor? n
  let entries := exportedAxiomsExt.getModuleEntries env i
  let (_, xs) ← entries.binSearch (n, #[]) (fun a b => Name.quickLt a.1 b.1)
  return xs

def audit (n : Name) (xs : Array Name) : IO Unit := do
  IO.println s!"{n} depends on {xs}"
  for ax in xs do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax} in {n}"

def imported (env : Environment) (n mod : Name) : IO (Array Name) := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"missing {n}"
  unless env.header.modules[i.toNat]!.module == mod do
    throw <| IO.userError s!"{n} did not come from {mod}"
  let some xs := importedAxioms? env n | throw <| IO.userError s!"missing axiom data for {n}"
  audit n xs
  return xs

def check (env : Environment) (n : Name) (type value : Expr)
    (expected : Array Name) : IO Environment := do
  let decl := Declaration.thmDecl {name := n, levelParams := [], type, value}
  let env ← match env.addDeclCore 0 0 decl none (doCheck := true) with
    | .ok checked => pure checked
    | .error err => throw <| IO.userError s!"kernel rejected {n}: {← (err.toMessageData {}).toString}"
  let xs := CollectAxioms.runM env (CollectAxioms.collectAndGet importedAxioms? n)
  audit n xs
  unless xs == expected do
    throw <| IO.userError s!"axiom discrepancy for {n}, expected {expected}"
  return env

/-- Recheck the actual term, not the proof-erased exported declaration. Each
root consists of one theorem. Check that all its references precede the root
in Lean's import order, then introduce the proof under a fresh name. -/
def replay (env : Environment) (n mod fresh : Name) : IO (Environment × Array Name) := do
  let xs ← imported env n mod
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"missing {n}"
  let some (.thmInfo v) := env.toKernelEnv.find? n |
    throw <| IO.userError s!"no proof body for {n}"
  for dep in v.type.getUsedConstants ++ v.value.getUsedConstants do
    let some j := env.getModuleIdxFor? dep | throw <| IO.userError s!"missing dependency {dep}"
    unless j.toNat < i.toNat do throw <| IO.userError s!"invalid dependency {n} → {dep}"
  return (← check env fresh v.type v.value xs, xs)

def run : IO Unit := do
  let env ← load
  IO.println s!"Loaded {env.header.modules.size} modules"
  for ns in [`CFSG, `Certificates, `TauCeti] do
    let count := env.header.modules.foldl (init := 0) fun total entry =>
      if entry.module.getRoot == ns then total + 1 else total
    IO.println s!"  {ns} modules: {count}"
  let localAxs ← imported env catalogue `DoroIntegration
  let targetAxs ← imported env target `DoroPilot.Statement
  let checkedSp := `Doro.Checked.sporadic
  let checkedList := `Doro.Checked.classification
  let (env, spAxs) ← replay env sporadic sporadicModule checkedSp
  let (env, listAxs) ← replay env classification classificationModule checkedList
  let deps := NameSet.ofList (localAxs ++ targetAxs ++ listAxs ++ spAxs).toList
  let proof := mkApp2 (mkConst catalogue) (mkConst checkedList) (mkConst checkedSp)
  discard <| check env conclusion (mkConst target) proof (deps.toArray.qsort Name.lt)
  IO.println s!"Kernel checked {conclusion} : {target}"

end CheckCached

public def main : IO Unit := CheckCached.run
