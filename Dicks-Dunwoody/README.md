# The Dicks–Dunwoody route for version 19

The two entry points in Kropholler/Printed.lean are
`Kropholler.V19.theorem13` and `Kropholler.V19.corollary45`.
Each takes `dd : Kropholler.V19.Theorem43` as a hypothesis. Its full definition is printed in audit.txt. This is an implication checked by Lean. The project does not prove the general Dicks–Dunwoody theorem.

Reference manuscript: Nansen Petrosyan, Boundary rank, gate projections and the Kropholler conjecture, version 19. Manuscript SHA-256
3cad1e115a405d55eaf5e44b1c0a185e6de2b47335613f96ffc77e6fad18328c

## Comparison with the manuscript

| Manuscript | Checked construction |
|---|---|
| Through Proposition 3.9 | The existing algebraic descent and coordinate proof of avoidance. The grading and orientation conventions are described in README.md. |
| Section 4.1 | FullU.lean uses the subtype of **all** clear orientations. The action is on this entire subtype. A side is the predicate that a clear orientation chooses it. Equal restrictions are equal predicates. |
| Lemma 4.1 | Finiteness of the restrictions separating two vertices, virtual inclusion of the restricted stabiliser, and finiteness of crossing sides are proved directly. The common multiplicity q is unnecessary for this proof. |
| Proposition 4.2 | DDTree.lean forms the connected graph of principal-component orientations on the full restricted system. Its wall boundaries are finite. The proof tracks stabilisers and the finite H-orbit. No higher-dimensional cubes or separate cocompactness assertion are required. |
| Opening of the main proof | Separation.lean proves unboundedness and then the counting argument for both sides on the chosen orbit. The separation count uses translates of one side. It counts a separating wall once, or twice when an element exchanges the sides. This constant factor does not affect boundedness. |
| Theorem 4.3 | Printed.lean encodes the theorem for connected undirected simple graphs with arbitrary vertex type in the source universe. The family is closed under complements and invariant under graph automorphisms. Connectivity of a side is expressed by testing every partition of that side for a joining edge. The hypothesis counts each boundary edge once. The conversion to the action-specific form proves the factor of two for ordered pairs, and derives minimality from connected sides. |
| Remark 4.4 | Cuts.tightAround and V19.through prove the finite incidence assertion. |
| Choice of a cut | V19.chooseSide proves by induction on the actual finite symmetric difference that some constituent has both sides large. The ideal used here is boundedness on the orbit. V19.viaDD takes the translates of that constituent. |
| From that cut to the splitting | The chosen wall has finite boundary and only finitely many translates through each edge. The same orientation tree, inversion removal, fixed vertex and universal property proofs as in the first development are applied. |
| Corollary 4.5 | The original H is retained in the reduction, in the finite orbit and in the final fixed-vertex assertion. |

## Details of the proof choices

A vertex u with finite H-orbit supplies the orbit O in the proof. Its trace on G is used to prove properness on that orbit. The trace differs from B by a P-finite set. The wallspace itself still uses all of U. The proof of unboundedness minimises a uniform separation bound outside a finite exceptional list. Boundedness would force almost all translates to agree at the origin, contradicting properness and the stabiliser calculation.

For the no-fixed-point step the development uses finite lists of changed orientation coordinates in place of listing edges on a geometric segment. The lemma smallBound shows that the pullback of a subset covered by finitely many two-sided translates of P yields bounded orbit intersection, since P has a finite orbit on boundary endpoints. This transfers the already selected cut into the shared tree proof. No optimal nesting or two-sided translate criterion is used to select the cut.

The checked conclusions are Theorem 1.3 and Corollary 4.5 conditional on Theorem 4.3. This does not certify every line or every intermediate lemma in the manuscript.

## Verification

With Lean 4.19.0, Bash and Python 3 installed, run `bash verify.sh` from the extracted directory. Route.lean traverses the declarations used in the two conditional proofs and checks for the new construction and the absence of the old selection route. Audit.lean prints the theorem hypotheses and the axiom report. An explicit hypothesis is visible in the theorem type and is not a global axiom.
