import Lean
import Kropholler
open Lean
run_cmd do
  let env ← getEnv
  for n in [``Kropholler.mainTheorem, ``Kropholler.kropholler] do
    let (_, s) := ((CollectAxioms.collect n).run env).run {}
    for req in [``Kropholler.Cuts.nested, ``Kropholler.Cuts.chooseBest,
                ``Kropholler.replacementTree, ``Kropholler.bassSerre] do
      unless s.visited.contains req do throwError "Missing {req} in {n}"
    if s.visited.contains `Kropholler.V19.Theorem43 then throwError "Unexpected dependency"
    logInfo m!"{n} passed the proof dependency checks"
