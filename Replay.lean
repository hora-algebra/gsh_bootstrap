import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean --run Replay.lean` in a built checkout.

Load the full project as data. Recreate its safe declarations in a second
environment with only Init and Std imported, using Lean's kernel replay API.
Check all public conclusions for extra axioms in the reconstructed
environment. The kernel does not run the tactics in the project.
-/

open Lean

def conclusions : Array Name := #[
  `GSH.generalized_star_height, `GSH.height_one, `GSH.optimal_bound,
  `GSH.exact_height, `GSH.height_realized, `GSH.normal_form,
  `GSH.uniform_construction, `GSH.starFree_iff_aperiodic, `GSH.sharp
]

def status (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  let base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let src ← importModules #[{module := `GSH}] {} (trustLevel := 0)
  let modules := src.header.moduleNames.filter fun m => (base.getModuleIdx? m).isNone
  for m in modules do
    unless (`GSH).isPrefixOf m do
      throw <| IO.userError s!"Unexpected non-Std module {m}"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut skipped := 0
  for (name, ci) in src.constants do
    if base.contains name then continue
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"Unexpected project axiom {name}"
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped+1
    if let .thmInfo _ := ci then proofs := proofs+1
    cs := cs.insert name ci
  status s!"Project modules {modules.size}, declarations {cs.size}, theorems {proofs}."
  status s!"Excluded from replay by Lean.Replay as unsafe or partial {skipped}."
  status "Replaying safe constants using Environment.replay on Init and Std."
  -- Replay one source module at a time. Two files may use the same private
  -- name. Preserve the entire checked kernel environment between batches
  -- while resetting the elaborator's per-file index of private names.
  let mut fresh := base
  let mut count := 0
  for m in modules do
    let some i := src.getModuleIdx? m
      | throw <| IO.userError s!"Missing module {m}"
    let some data := src.header.moduleData[i.toNat]?
      | throw <| IO.userError s!"Missing module data for {m}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    -- Lookup in the kernel table includes already replayed declarations,
    -- including equations independently generated in several modules.
    for c in data.constants do
      if (fresh.toKernelEnv.find? c.name).isNone then
        batch := batch.insert c.name c
    try
      let result ← Environment.replay batch fresh
      fresh := Environment.ofKernelEnv result.toKernelEnv
    catch ex =>
      throw <| IO.userError s!"Replaying {m} failed. {ex}"
    count := count+1
    if count%50=0 then status s!"Replayed {count} modules, through {m}."
  let mut checked := 0
  for (name, ci) in cs do
    if ci.isUnsafe || ci.isPartial then continue
    let some c := fresh.toKernelEnv.find? name
      | throw <| IO.userError s!"Missing {name} after replay"
    unless c.type == ci.type do
      throw <| IO.userError s!"Type mismatch after replay for {name}"
    checked := checked+1
  status s!"The kernel accepted {checked} declarations."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut st : CollectAxioms.State := {}
  for c in conclusions do
    let some (.thmInfo _) := fresh.toKernelEnv.find? c
      | throw <| IO.userError s!"Missing theorem {c}"
    let (_, s) := ((CollectAxioms.collect c).run fresh).run st
    st := s
    status s!"Checked {c}"
  for ax in st.axioms do
    unless allowed.contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  status s!"Axioms of the conclusions together {st.axioms}."
  status s!"Replay and dependency audit passed in {(← IO.monoMsNow)-start} ms."
