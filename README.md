# The Kropholler conjecture in Lean 4

Two formulations of the proof in Nansen Petrosyan’s *Boundary rank, gate projections and the Kropholler conjecture*.

Both projects prove a nontrivial splitting with an edge group commensurable with a finite intersection of conjugates of H under the two-sided invariance hypothesis. With only right invariance, the conclusion gives commensurability with a subgroup of H. In both cases the original H fixes a vertex of the associated tree.

| Project | Main theorem and corollary | Nested cuts |
|---|---|---|
| [Independent](Independent/README.md) | [Kropholler.mainTheorem and Kropholler.kropholler](Independent/Kropholler/Main.lean) | Optimal nesting is proved internally. |
| [Dicks–Dunwoody](Dicks-Dunwoody/README.md) | [Theorem 1.3 and Corollary 4.5](Dicks-Dunwoody/Kropholler/Printed.lean) | Both statements explicitly assume Theorem 4.3. |

Start with **Independent** to check the unconditional conclusions. **Dicks–Dunwoody** follows Section 4 of the manuscript more closely. It restricts the walls to the full set of vertices outside the forbidden corners. The unconditional proof uses a single orbit. Both use combinatorial orientations and prove the one-edge Bass–Serre argument by universal properties.

The projects share mathematical arguments and copies of Lean source files. Each directory is self-contained. They use the same Lean module names and should be built separately.

## Verify

Install Lean 4.19.0 with Lake, Bash and Python 3. Each project includes its own toolchain pin and has no third-party package dependencies. From the repository root run either or both commands.

```bash
bash Independent/verify.sh
bash Dicks-Dunwoody/verify.sh
```

The scripts build the proofs, check the dependency route, regenerate the audit and check the reported axioms against the allowlist of propext, Classical.choice and Quot.sound. The Dicks–Dunwoody hypothesis appears in the types of the conditional theorems. An axiom report alone does not display hypotheses.

See each project’s STATUS.md for the definitions of the tree action, amalgamated product and HNN extension. Lean checks the formal statements. Comparing their definitions with the manuscript remains a mathematical review task.
