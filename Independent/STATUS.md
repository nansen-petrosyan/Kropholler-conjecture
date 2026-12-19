# Checking the splitting statements

Open Kropholler/Main.lean and compare the statements of mainTheorem and kropholler with the main theorem and the corollary labelled ordinary in the manuscript. Audit.lean prints the definitions and the dependencies of both conclusions.

| Mathematical term | Lean declaration | Module |
|---|---|---|
| Group and subgroup | Grp, Sub | Groups |
| Right and left cosets | rc, lc | Groups |
| P-finiteness and virtual containment | RelFin, Pre | Groups |
| Exact left and right invariance | leftInv, rightInv | Boundary |
| Properness and almost invariance | proper, almost | Boundary |
| Finite intersection of conjugates | Intersection | Uniform |
| Subgroup inclusion and commensurability | Below, Comm | Index |
| Finite generation by a given list | Generates | Reduction |
| Crossing of subsets | Cross | Double |
| Finiteness via containment in a list | Orientation.FiniteSet | Orientation |
| Orbit of right translates | RightFinite | Recut |
| Tree with one oriented edge orbit | OneEdge | Bridge |
| Geometric splitting | TreeSplitting | Tree |
| Homomorphisms and uniqueness | OnSub, HomLaw, ExtendsOn, UniqueHom | Frames |
| Algebraic universal properties | Amalgam, HNN | BassSerre |
| Joint conclusion | Splitting | Main |

## Reading the definitions

For an action T on V with distinguished vertices x,y, the edges are the pairs (gx,gy) as g ranges through G. Repetitions give the same edge. OneEdge.connected says every predicate constant along edges is constant on V. This is the cut criterion for connectedness. OneEdge.bridge supplies a cut across the base edge with no other edge across it, including no reverse edge. OneEdge.sep translates this assertion to every edge. Thus every edge is a bridge and the underlying graph is a tree. The action preserves the orientation. The fields moving and elliptic exclude a global fixed vertex and give an H-fixed vertex, respectively.

Act.cosets identifies each orbit with the left cosets of its stabiliser by proving the exact equality criterion for representatives. Applied to ordered pairs, it gives the edge cosets G/K. OneEdge.vertices accounts for every vertex. In the two-orbit case the endpoints of gK are gU and gW, where U and W stabilise x and y. In the one-orbit case y=tx, so they are gU and gtU. These are the Bass–Serre coset trees of the very same subgroups used in Splitting.

Amalgam states that K is the intersection, proper in both factors, that the factors generate G, and that every compatible pair of homomorphisms to an arbitrary target group extends uniquely. HNN uses the subgroup U and a stable letter t outside U, with K = U ∩ tUt⁻¹ and edge embeddings k and t⁻¹kt. Its universal property quantifies over a homomorphism f on U and a target element s satisfying f(k)s = s f(t⁻¹kt). The conclusion fixes the image of t to be s. OnSub represents a map on a subgroup by a total function whose values outside the subgroup are ignored. The target universe w is independent of the source universe u. The universal properties specify the algebraic constructions directly.

## Scope

The development proves the two conclusions by a variant of the proof. It uses combinatorial orientations, a finite-crossing replacement and optimal nested cuts. It does not formalise all general results cited in the paper, the full Dicks–Dunwoody generating-family theorem, or every intermediate statement about CAT(0) metrics. The one-edge Bass–Serre argument is proved internally. The correspondence of the formal definitions to the manuscript is a mathematical review question. Lean checks the formal statements.

Run `bash verify.sh` in a clean extraction with the pinned Lean toolchain. The bundled audit.txt is sample output and is regenerated on each run. There are no external package dependencies.
