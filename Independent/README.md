# Independent proof of the Kropholler conjecture

Reference manuscript: Nansen Petrosyan, Boundary rank, gate projections and the Kropholler conjecture, version 19. Manuscript SHA-256
3cad1e115a405d55eaf5e44b1c0a185e6de2b47335613f96ffc77e6fad18328c

**The main theorem and the right-invariant corollary are proved in Lean.** Start with Kropholler/Main.lean. The geometric and algebraic descriptions of the splitting share one tree, one oriented edge and the same edge stabiliser.

* `Kropholler.mainTheorem` takes left and right H-invariance, H-almost invariance and H-properness. Its splitting subgroup is commensurable with a nonempty finite intersection of conjugates of H.
* `Kropholler.mainStrong` additionally gives a subgroup of H commensurable with that same splitting subgroup.
* `Kropholler.kropholler` assumes only right invariance in addition to properness and almost invariance. Its splitting subgroup is commensurable with a subgroup of H.

All three take a finite generating list. Each conclusion includes a vertex fixed by the original H. See STATUS.md for the exact meaning of the splitting and for differences from the manuscript.

## Reproduce

Use Lean 4.19.0 (see lean-toolchain), Lake, Bash and Python 3. Run
```
bash verify.sh
```
from the extracted project. No Mathlib or external Lean packages are needed. A clean copy can be checked without network access once the pinned toolchain is installed. Route.lean checks that the final proofs use optimal nesting. The script builds the modules, scans for placeholders and prints transitive axiom dependencies of the listed declarations. Python checks the report against the standard allowlist propext, Classical.choice and Quot.sound. The authoritative check is Lean's kernel. The experimental tactic warnings on this Lean release refer to grind, which generates kernel-checked proof terms.

## Intermediate replacement theorems

Kropholler.finiteCrossingReplacement (Recut.lean) proves, from the hypotheses of the bi-invariant conjecture, the existence of a subgroup P contained in H and a left P-invariant, P-proper, P-almost invariant set D. The right H-orbit of D is finite, and only finitely many distinct left translates cross D. P is commensurable with a finite nonempty intersection of conjugates of H. This proof does not use an axiom for cubulation or for gate projections. The right H-orbit need not be a singleton according to this conclusion.

Kropholler.ordinaryReplacement (Patterns.lean) proves the same finite-crossing conclusion under just right invariance, almost invariance and properness. In this case P is contained in H, and the statement omits the finite intersection condition. The right orbit is still taken under the original H. Both results are proved before any tree construction.

## Algebraic descent

Read Kropholler/Reduction.lean and Audit.lean. The theorem Kropholler.reduction starts with any group G, a finite list S generating it by words, H a subgroup and A a left and right H-invariant, H-proper, H-almost invariant set. It constructs an admissible pair (P,B), where B remains right H-invariant. Both alternatives of the relatively finite corners lemma hold, and P is commensurable with a nonempty finite intersection of conjugates of H. No geometry is assumed here.

The group structure is given by multiplication, a left identity, associativity and left inverses. The remaining laws are proved. Subgroups are predicates with the usual closure properties. The convention for left and right cosets is fixed in Groups.lean. Pre P Q means that P is covered by finitely many left Q-cosets with representatives in P. Intersecting with P gives precisely finite index of the intersection in P. RelFin uses finite covers by right cosets. Word generation allows the usual symmetric list. The algebra uses complements and intersections, which also generate finite unions.

## Correspondence

* Basic, Neumann, Groups, Cover. Finite samples, simultaneous escape under a group of transformations, elementary group laws, Lemma 2.2 including the intersection requirement.
* Boundary, Uniform. Lemma 2.3 via a symmetric-difference span and closure under intersections. Repeated pieces are combined by union.
* Index, Expand. Normalisation of commensurability classes, decomposition into distinct cosets by parity. The implementation uses the size of the lower set in the original finite list, with repetitions, as a strictly increasing grading. This can differ numerically from the longest-chain height in Definition 2.5. Only strict increase is used in the descent. The capacity counts distinct generator-coset pairs at the top grade.
* Detection, Stabilisers. Uniqueness and both stabiliser bounds of Lemma 2.4, simultaneous detection (Lemma 2.8).
* Profile, Descent. Existence of ranked profiles, translation and complement transport, rank inequality in Lemma 2.9 and top-support inclusion at the common rank needed in the proof, and the adjacent-corner counting contradiction.
* Relative, Corner, Minimal, Reduction. Relative finiteness, corner almost invariance, least admissible pair, both cases of Lemma 2.10, and identification of the subgroup class.
* Double. The finite double-coset bound of Lemma 3.4 directly on the translates, before cubulation.
* Avoid. The simultaneous escape step in Lemma 3.3(3) and minimisation argument of Proposition 3.9, **conditional on** the explicitly bundled gate, transport, invariance and selection data. This is a separate generic theorem, not yet applied to the constructed group.


* Orientation, Eliminate. Direct coordinate construction of finite-orbit projections. Retain the flipped coordinates of finite subgroup orbit and reset all others to the origin. Simultaneous approximation uses a finite list of representatives for the orbit of the projected vertex. The proof of the finite corner count works on these coordinates.
* Walls, Seeds, Forbidden. A vertex records the sides whose membership differs from the principal orientation at 1. Pairwise consistency is encoded by a common witness for each pair of truth values. Infinite-orbit coordinates are obtained using a nonempty generator boundary. Seed.eliminate implements the avoidance proof for these actual translates using the direct projection argument. The generic counting theorem in Avoid is also checked separately.
* Restricted. Select finitely many seeds using double cosets. Prove that only finitely many translates cross the base wall on clear vertices. The construction needs only the failure of one direction of virtual inclusion.
* Recut. Pull the base halfspace back to G along the orbit of one clear vertex with finite H-orbit. The resulting subset differs from B by a P-finite set. Its distinct crossing translates and its orbit under right H-translation are finite. This alternative formulation bypasses the need to introduce a general CAT(0) metric space at this stage.

* Patterns. Dunwoody–Roller reduction using the functions h ↦ A(hx) on H. The finite set of possible patterns up to translation follows by induction on words. The stabiliser of a suitable pattern yields a subgroup L of H. Its fibre is left L-invariant, right H-invariant, L-proper and L-almost invariant. The ordinaryReplacement theorem then uses the original H for the final projection.

* Count, Cuts, Optimal, Action. Finite sets and cardinalities, finiteness of minimal cuts through an edge, crossing counts and optimal nesting. The proof selects one nested orbit by minimising boundary size and then the number of crossing competitors.
* Dust. The ideal of subsets covered by finitely many two-sided translates of P. Neither side of the replacement set is small in this ideal. This takes the role of unboundedness on an orbit in the manuscript.
* Dual, DualGraph, Orbit, Select. Consistent orientations, connectivity by single-wall flips, finite boundaries, comparison of stabilisers and selection of the nested family.
* Centre, Bridge, Subdivision, Tree. Count supersets among the sides disputed by the finite H-orbit. A tie is confined to one wall. If H reverses that wall it fixes the midpoint. Subdivision is used when G has an inversion. The action has no global fixed vertex, and the splitting edge can be translated to arrange its stabiliser commensurable with P itself.
* Integrate, Generation, Frames, BassSerre, Main. An increment on each oriented edge has a potential. First solve any finite list of equations by modifying the potential on one side of a bridge. Connectedness makes each normalised vertex value determined by a finite list. These values give a global solution. This extends compatible subgroup homomorphisms, and generation proves uniqueness. The proof handles the amalgam and HNN cases separately.
