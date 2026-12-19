import Lean
import Kropholler
open Lean
run_cmd do
  let env ← getEnv
  for n in [``Kropholler.V19.theorem13, ``Kropholler.V19.corollary45] do
    let (_, s) := ((CollectAxioms.collect n).run env).run {}
    for req in [``Kropholler.V19.specialise43, ``Kropholler.V19.viaDD,
                ``Kropholler.V19.chooseSide, ``Kropholler.V19.systemU,
                ``Kropholler.V19.deepOrbit, ``Kropholler.V19.crossesU,
                ``Kropholler.Cuts.tightAround, ``Kropholler.bassSerre] do
      unless s.visited.contains req do throwError "Missing {req} in {n}"
    for old in [`Kropholler.mainTheorem, `Kropholler.kropholler,
                `Kropholler.Cuts.nested, `Kropholler.Cuts.chooseBest,
                `Kropholler.finiteCrossingReplacement, `Kropholler.ordinaryReplacement,
                `Kropholler.replacementTree, `Kropholler.notDust] do
      if s.visited.contains old then throwError "Unexpected {old} in {n}"
    logInfo m!"{n} passed the proof dependency checks"
