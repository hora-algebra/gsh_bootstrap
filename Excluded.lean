import Lean.Replay
/-! Inspect compiler-generated declarations excluded from safe replay. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let src ← importModules #[{module := `GSH}] {} (trustLevel := 0)
  let mut skipped := ({} : NameSet)
  let mut nu := 0
  let mut np := 0
  for (n, ci) in src.constants do
    if base.contains n then continue
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped.insert n
      if ci.isUnsafe then nu := nu+1
      if ci.isPartial then np := np+1
  IO.println s!"Unsafe {nu}, partial {np}."
  for n in skipped do
    IO.println n
  let mut deps := 0
  for (n, ci) in src.constants do
    if base.contains n || skipped.contains n then continue
    for k in ci.getUsedConstantsAsSet do
      if skipped.contains k then
        IO.println s!"{n} uses {k}"
        deps := deps + 1
  unless deps == 0 do throw <| IO.userError "Safe declarations depend on excluded ones"
  IO.println "No safe project declaration uses an excluded declaration."
