# Vertex-minor threshold paper: Mathlib formalization

Companion to `../vertex-minor-threshold-lean/` (the Mathlib-free arithmetic). This project
formalizes the linear-algebra, counting and probability steps of the paper
*Two-point concentration for edgeless vertex-minors of random graphs* that need Mathlib.

Toolchain `leanprover/lean4:v4.31.0-rc1`; Mathlib pinned at
`0ed37c9258f123a2c76a2175596f75c2bd50f941`.

```
lake build                 # builds VertexMinorMathlib
lake env lean AxiomAudit.lean
```

No `sorry`, no `admit`, no new axioms. `audit_output.txt` lists the axioms of every theorem:
only `propext`, `Classical.choice`, `Quot.sound`.

| Module | Paper step | Main theorems |
|---|---|---|
| `PairConstraint` | Lemmas `exactpair`/`orthpair`: the constraint `h ≥ k + l − 2s` | `pair_constraint`: for a nondegenerate bilinear form on a `2n`-dimensional space and isotropic `L`, `P`, `Q` with `dim P = dim Q = n`, `dim(L∩P) + dim(L∩Q) + dim(P∩Q) ≤ n + 2 dim(L∩P∩Q)` |
| `FramePairs` | Frame-pair counts `N_h = q^n C(n,h)(q−1)^h` (Lemma `first`, Prop. `fm`, Thms `corank`, `qudit`) | `card_sphere`, `card_pairs`, `sum_pairs` (frames as words, distance = Hamming distance) |
| `Nullity` | Equation `(nullity)` | `finrank_graph_inf_frame`: `dim(L_A ∩ P_t) = dim ker(A[S] − diag 1_{t=Y})` over any field (over `𝔽₂` this is the paper's `A[S] + diag d`) |
| `Lip` | Lemma `lip` and Remark `coupling` | `finrank_inf_le_of_codim_le_one`, `lip` (for any finite menu of frames) |
| `SecondMoment` | Chebyshev step of Thms `upper`/`orthupper`, the variance identity, variance clipping, the graph patch | `second_moment`, `chebyshev_event`, `var_ratio_identity`, `var_le_quarter`, `l2_triangle`, `var_clip`, `var_clip_interval`, `clip_error`, `cond_prob_le`, `cond_sq_le` |
| `Euler` | Euler's identity (finite form) used in Lemma `first`, Thm `qudit` | `euler_finite`, `euler_finite_field` |

The random object is modelled as a finite type with the uniform measure (`E`, `Pr`, `Var` in
`SecondMoment`), which is exactly the paper's setting (a uniform Lagrangian or graph).

## Not formalized here

See the paper's Appendix B for the list (subspace counts over `𝔽_q` and Witt transitivity, the Bouchet /
Goodenough–Sales identity, the dual polar spectrum, the MacWilliams recurrence, the quantum
corollaries, and all asymptotics, including the Euler limit).
