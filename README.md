# Two-point concentration for edgeless vertex-minors of random graphs: companion

Check programs and Lean projects for the paper *Two-point concentration for edgeless
vertex-minors of random graphs* by John Tripodo. Appendix A of the paper lists the check
programs and Appendix B the Lean modules. Paths below are relative to this directory.

None of the programs verifies an asymptotic inequality; those rest on the written proofs. The
Lean development formalizes arithmetic, linear-algebra, counting and finite-probability steps
and does not certify any of the main theorems.

## Exact finite checks (Appendix A)

Each command prints the output stored next to it (`*_output.txt`). All were rerun on
1 December 2026 and reproduced byte for byte. Python 3 with NumPy (for `checks/check.py`) and Node.js.

| Command | Checks |
|---|---|
| `node two_point/check.js` | exact pair law, literal enumeration, n ≤ 4 |
| `python3 two_point/independent_pair_law.py 1 2 3 4 5` | exact pair law and one-kernel law, independent program, n ≤ 5 |
| `python3 alternating/orthogonal_pair_law.py 1 2 3 4 5 6` | orthogonal pair law, n ≤ 6 |
| `python3 alternating/moment_ratio.py 30 60 120 240` | exact moment ratios, three models (about three minutes) |
| `python3 checks/check.py 2 3 4` | T_n, dual polar spectrum, variance bounds, Lipschitz lemma, n ≤ 4 |
| `python3 checks/identity.py 3 4 5 6` | the vertex-minor identity for every labeled graph on at most 6 vertices |
| `python3 qudit/qudit_pair_law.py 3 1 2 3 4` (also `5 1 2 3`, `7 1 2`) | the F_p pair law |
| `python3 qudit/qudit_moment_ratio.py 3 30 60 120` (also `5 30 60 120`) | exact F_p moment ratios |

## Lean projects (Appendix B)

```
cd vertex-minor-threshold-lean
lake build                        # 10 jobs from a clean checkout
lake env lean AxiomAudit.lean     # compare with audit_output.txt
cd ../vertex-minor-threshold-mathlib
lake exe cache get $(awk '/^import Mathlib/{print $2}' VertexMinorMathlib/*.lean | sort -u)
lake build                        # six source modules plus the project root
lake env lean AxiomAudit.lean
```

The December 1 axiom audits cover 50 arithmetic declarations and 24 Mathlib-based declarations.

Toolchain `leanprover/lean4:v4.31.0-rc1`. Every audited theorem depends on at most `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry` and no added axiom. Each project has
its own README with a module table, and a `BUILD_RECEIPT.txt`.

Original companion code and documentation by John Tripodo are available under Apache-2.0. The paper describes the use of AI systems in constructing the checks and formalization.
