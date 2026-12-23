import LeanPool.OrdinaryChowla.Terminal.Proof
import LeanPool.OrdinaryChowla.Minimax.Complete
import LeanPool.OrdinaryChowla.Direct.Main
import LeanPool.OrdinaryChowla.Ladder.ThetaGRH
import LeanPool.OrdinaryChowla.Targets
import LeanPool.OrdinaryChowla.Paper.Patterns
import LeanPool.OrdinaryChowla.Paper.IntervalComparison
import LeanPool.OrdinaryChowla.Paper.Criterion
import LeanPool.OrdinaryChowla.Paper.Lengths
import Lean

-- Diagnostic based on Dharmavati213's per-declaration scan.
-- https://github.com/leanprover-community/riemann-hypothesis/issues/7560#issuecomment-7198168985

/-! Give every theorem and definition of the project modules back to the kernel, from this file,
which is not a `module`, so every definition is visible to the kernel (as in an export replay).

Each constant `c` is re-added as a fresh constant `_recheck.c` with the same type and value.
Env vars: RECHECK_OUT (output file), RECHECK_SHARD / RECHECK_SHARDS (which part to check). -/
open Lean Elab Command

def isProjMod (m : Name) : Bool :=
  let r := m.getRoot
  r == `LeanPool || r == `Solution

run_cmd liftTermElabM do
  let env ← getEnv
  let some out ← IO.getEnv "RECHECK_OUT" | throwError "set RECHECK_OUT"
  let shard := ((← IO.getEnv "RECHECK_SHARD").getD "0").toNat!
  let shards := ((← IO.getEnv "RECHECK_SHARDS").getD "1").toNat!
  let h ← IO.FS.Handle.mk out .write
  let mods := env.header.moduleNames
  let maxHb : USize := (4000000 * 1000 : Nat).toUSize
  let mut idx : Nat := 0
  let mut checked : Nat := 0
  let mut failed : Nat := 0
  for mi in [0:env.header.moduleData.size] do
    let m := mods[mi]!
    unless isProjMod m do continue
    for n in env.header.moduleData[mi]!.constNames do
      idx := idx + 1
      unless idx % shards == shard do continue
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
      let t0 ← IO.monoMsNow
      match env.toKernelEnv.addDeclCore maxHb 0 decl none with
      | .ok _ =>
        let dt := (← IO.monoMsNow) - t0
        if dt ≥ 2000 then h.putStrLn s!"SLOW\t{dt}\t{m}\t{n}"
      | .error e =>
        failed := failed + 1
        let dt := (← IO.monoMsNow) - t0
        let msg ← (e.toMessageData {}).toString
        let msg := (msg.replace "\n" " ").take 300
        h.putStrLn s!"FAIL\t{dt}\t{m}\t{n}\t{msg}"
      h.flush
  h.putStrLn s!"DONE\tchecked {checked}\tfailed {failed}"
  h.flush
