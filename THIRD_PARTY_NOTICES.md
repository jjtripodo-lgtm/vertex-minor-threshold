# Third-party materials

The original verification programs, Lean project sources and documentation are distributed under Apache-2.0. The repository includes the observed outputs of the finite checks and Lean audits.

Lean 4 (`v4.31.0-rc1`) and Mathlib (`0ed37c9258f123a2c76a2175596f75c2bd50f941`) are fetched separately and use Apache-2.0. The transitive Lake dependencies retain their upstream licenses. Their exact Git URLs and revisions appear in `vertex-minor-threshold-mathlib/lake-manifest.json`.

The finite checks use Python, NumPy and Node.js as external dependencies. See the root README for the commands and arguments used to reproduce their outputs.
