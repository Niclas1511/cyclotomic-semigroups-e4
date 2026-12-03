import CyclotomicE4
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Audit the checked declarations of the public library and their transitive
dependencies. The separate challenge is intentionally outside this environment. -/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let constants := env.checked.get.constants
  let modules := env.allImportedModuleNames
  if modules.contains `CyclotomicE4.Challenge then
    throwError "The public library imports CyclotomicE4.Challenge"
  let project := constants.fold (init := #[]) fun (names : Array Name) name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if (`CyclotomicE4).isPrefixOf modules[idx.toNat]! then names.push name else names
    | none => names
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameHashSet := {}
  let mut pending : Array (Name × Option Name) := project.map (·, none)
  while !pending.isEmpty do
    let (name, referrer) := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let reference := match referrer with
      | none => m!"in the public library"
      | some parent => m!"referenced by {parent}"
    let some info := constants.find? name
      | throwError "Dependency audit: missing declaration {name} ({reference})"
    let source := (env.getModuleIdxFor? name).map (fun idx => modules[idx.toNat]!)
    let location := m!"in {source.getD env.mainModule}, {reference}"
    if info.isUnsafe then
      throwError "Dependency audit: unsafe declaration {name} ({location})"
    if let .axiomInfo _ := info then
      unless permitted.contains name do
        throwError "Dependency audit: unpermitted axiom {name} ({location})"
    let mut dependencies := info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      dependencies := dependencies ++ value.getUsedConstants
    match info with
    | .inductInfo val => dependencies := dependencies ++ val.ctors.toArray ++ val.all.toArray
    | .recInfo val =>
      dependencies := dependencies ++ val.all.toArray
      for rule in val.rules do
        dependencies := (dependencies.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
    pending := pending ++ dependencies.map (·, some name)
  logInfo m!"Dependency audit checked {project.size} project declarations and {seen.size} reachable constants"
