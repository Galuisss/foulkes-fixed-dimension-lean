import LeanExport.Basic

open Lean

/-- Export the safe declarations of every project module, with their dependencies. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Foulkes }] {}
  let mut roots := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    if (`Foulkes).isPrefixOf mod.module then
      for info in data.constants do
        unless info.isUnsafe || info.isPartial do
          roots := roots.push info.name
  LeanExport.dumpEnv env (some roots.toList)
