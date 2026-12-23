import Lean

-- Direct diagnostic for the compact GRH modules. This uses an ordinary private
-- import, with no initialization of tactic extensions, as in LeanChecker.
-- Adapted from Dharmavati213's per-declaration test at
-- https://github.com/leanprover-community/riemann-hypothesis/issues/7560#issuecomment-7198168985
open Lean

def groupOf (m : Name) : Nat :=
  if [`LeanPool.GeneralizedRiemannHypothesis.New.Main,
      `LeanPool.GeneralizedRiemannHypothesis.New.Data.Magnitudes,
      `LeanPool.GeneralizedRiemannHypothesis.New.Filling.FillingData,
      `LeanPool.GeneralizedRiemannHypothesis.New.Filling.NearTerms,
      `LeanPool.GeneralizedRiemannHypothesis.New.Columns.SizeEstimates,
      `LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.ComplexShells].contains m then 0
  else if (`LeanPool.GeneralizedRiemannHypothesis.New).isPrefixOf m then 1
  else if (`LeanPool.GeneralizedRiemannHypothesis).isPrefixOf m then 2
  else 3

def progress (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

def main : IO Unit := do
  initSearchPath (← findSysroot)
  progress "Loading GRH constants"
  let env ← importModules #[{module := `LeanPool.GeneralizedRiemannHypothesis.Main}] {}
    (leakEnv := true)
  let out := "scan.log"
  let h ← IO.FS.Handle.mk out .write
  let mods := env.header.moduleNames
  let maxHb : USize := (4000000 * 1000 : Nat).toUSize
  let mut checked : Nat := 0
  let mut failed : Nat := 0
  progress s!"Loaded {mods.size} modules"
  for group in [0:3] do
    for mi in [0:env.header.moduleData.size] do
      let m := mods[mi]!
      unless groupOf m == group do continue
      for n in env.header.moduleData[mi]!.constNames do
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
        let t0 ← IO.monoMsNow
        match env.toKernelEnv.addDeclCore maxHb 1000 decl none with
        | .ok _ =>
          let dt := (← IO.monoMsNow) - t0
          if dt ≥ 2000 then h.putStrLn s!"SLOW\t{dt}\t{m}\t{n}"
        | .error e =>
          failed := failed + 1
          let dt := (← IO.monoMsNow) - t0
          let msg ← (e.toMessageData {}).toString
          let msg := (msg.replace "\n" " ").take 300
          progress s!"Rejected {m} {n} {msg}"
          h.putStrLn s!"FAIL\t{dt}\t{m}\t{n}\t{msg}"
        h.flush
    progress s!"Group {group} done, {checked} checked, {failed} failures"
  h.putStrLn s!"DONE\tchecked {checked}\tfailed {failed}"
  h.flush
  if failed > 0 then throw <| IO.userError s!"{failed} declaration(s) rejected"
