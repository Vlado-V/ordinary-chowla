import Lean

-- Direct diagnostic for the compact GRH modules. This uses an ordinary private
-- import, with no initialization of tactic extensions, as in LeanChecker.
-- Adapted from Dharmavati213's per-declaration test at
-- https://github.com/leanprover-community/riemann-hypothesis/issues/7560#issuecomment-7198168985
open Lean

def literals (e : Expr) : IO (Array Nat) := do
  let r ← IO.mkRef (#[] : Array Nat)
  e.forEach fun t => do
    if let .lit (.natVal n) := t then
      if n ≥ 100 ∧ n < 10 ^ 45 then
        r.modify fun a => if a.contains n then a else a.push n
  return (← r.get)

def progress (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

-- The C++ kernel's counter accumulates on a worker thread. Lean resets
-- that counter on entering a task. Wait for each result before moving on.
def measureOne (env : Lean.Kernel.Environment) (limit depth : USize)
    (decl : Declaration) : IO (Option String) := do
  match env.addDeclCore limit depth decl none with
  | .ok _ => return none
  | .error ex => return some (← (ex.toMessageData {}).toString)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let opts := ((← IO.FS.readFile "wanted.txt").trimAscii.toString.splitOn "\n").filter (!·.isEmpty)
  let names := ((← IO.FS.readFile "names.txt").trimAscii.toString.splitOn "\n").filter (!·.isEmpty)
  let roots := opts.toArray.map String.toName
  let cap := ((← IO.getEnv "SCAN_LIMIT").getD "1000").toNat!.toUSize
  progress s!"Checking {roots.size} modules, filter size {names.length}, depth {cap}"
  let env ← importModules (roots.map fun m => { module := m }) {} (leakEnv := true)
  let out := (← IO.getEnv "RECHECK_OUT").getD "scan.log"
  let h ← IO.FS.Handle.mk out .write
  let mods := env.header.moduleNames
  let maxHb := ((← IO.getEnv "CHECK_BUDGET").getD "12000000").toNat!.toUSize
  let mut checked : Nat := 0
  let mut failed : Nat := 0
  progress s!"Loaded {mods.size} modules"
  for _ in [0:1] do
    for mi in [0:env.header.moduleData.size] do
      let m := mods[mi]!
      unless roots.contains m do continue
      for n in env.header.moduleData[mi]!.constNames do
        unless names.isEmpty || names.contains n.toString do continue
        let some ci := env.find? n | continue
        let n' := `_recheck ++ n
        let decl? : Option Declaration := match ci with
          | .thmInfo v => some (.thmDecl { v with name := n' })
          | .defnInfo v =>
            if v.safety == .safe then
              some (.defnDecl { v with name := n', all := [n'], hints := .opaque })
            else none
          | _ => none
        let some decl := decl? | continue
        checked := checked + 1
        if checked % 1000 == 0 then progress s!"Checked {checked}, {m}, failures {failed}"
        progress s!"Inspect {checked} {m} {n}"
        let t0 ← IO.monoMsNow
        let task ← IO.asTask (measureOne env.toKernelEnv maxHb cap decl)
        let msg? ← match task.get with
          | .ok v => pure v
          | .error ex => throw ex
        match msg? with
        | none =>
          if !names.isEmpty then progress s!"Accepted {n}"
          let dt := (← IO.monoMsNow) - t0
          if dt ≥ 500 then h.putStrLn s!"SLOW\t{dt}\t{m}\t{n}"
        | some msg =>
          failed := failed + 1
          let dt := (← IO.monoMsNow) - t0
          let msg := (msg.replace "\n" " ").take 300
          let details := s!"type numerals {← literals ci.type} value numerals {← literals (ci.value?.getD ci.type)}"
          progress details
          h.putStrLn details
          progress s!"Rejected {m} {n} {msg}"
          h.putStrLn s!"FAIL\t{dt}\t{m}\t{n}\t{msg}"
        h.flush
    progress s!"Done, {checked} checked, {failed} failures"
  h.putStrLn s!"DONE\tchecked {checked}\tfailed {failed}"
  h.flush
  if checked == 0 then throw <| IO.userError "Empty check"
