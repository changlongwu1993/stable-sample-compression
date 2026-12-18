# An Exponential Separation Between Stable and Unrestricted Sample Compression

Changlong Wu · University of Arizona

[Read the paper](paper/stable_compression.pdf) · [Main statements](Paper.lean) · [Verification log](Verification.txt)

A stable compression scheme must reconstruct the same predictor on the entire domain after any subset of the discarded examples is deleted. The retained examples and the auxiliary message may change.

For every integer $d \ge 1$, the paper gives a finite binary class of VC dimension $d$ with the following properties.

- Every stable scheme needs $\Omega(2^{d/2}/d^{1/4})$ retained examples, even with unrestricted side information and improper reconstruction.
- A scheme without the stability requirement can use at most $80(d+1)$ unlabeled sample points with no side information.
- The recursive and non-clashing teaching dimensions are both one.

This answers the question about quadratic stable compression. The classical linear sample compression conjecture remains open.

## Start with the statements

[Paper.lean](Paper.lean) defines the grid, threshold cuts, labeled samples, stability, shattering, teaching and the two unrestricted compression models. The statements use predictors valued in `Prop`. A predictor fits a sample when its truth value at each sampled location agrees with the Boolean label.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1, exponential separation with one cutoff for every support size and message alphabet | `Paper.separation_at` |
| Theorem 2, grid lower bound for $M > 2k^2+k$ | `Paper.grid_at` |
| Existential versions of the main theorems | `Paper.separation`, `Paper.grid` |
| Stability and supports for nonempty message alphabets | `Paper.messages_iff` |
| Finite order reduction on any finite linearly ordered set | `Paper.order_reduction` |
| Ramsey parameters and the recursive sufficient cutoff | `Paper.gridCutoff_formula`, `Paper.gridCutoff_le_explicitSide`, `Paper.grid_explicit` |
| Shattering, teaching and proper stability | `Paper.shattering`, `Paper.teaching`, `Paper.proper` |
| Unrestricted labeled and pure unlabeled schemes | `Paper.labeled`, `Paper.unlabeled` |

The separation theorem states three exact inequalities in `Paper.Bounds`. The exponential rate follows by taking fourth roots in $4^d \le 144 \, d \, k^4$. The estimates concern the worst case over realizable finite samples, including the empty sample.

## Reproduce the Lean check

The project pins Lean 4.19.0 and mathlib v4.19.0. Install [elan](https://github.com/leanprover/elan), Git and Python 3.9 or newer. In the repository root, run

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

The first two commands fetch the dependencies and compiled mathlib cache. The checker uses the Python standard library. It builds the 20 modules under [StableCompression/](StableCompression/), the umbrella module, `Paper.lean` and `Alignment.lean` into a fresh temporary directory with warnings treated as errors. It then runs [Audit.lean](Audit.lean) and checks the axiom dependencies of 94 distinct declarations. The expected final line is

```text
PASS all 23 project modules and 94 axiom audits.
```

The checker accepts only `propext`, `Classical.choice` and `Quot.sound` in the axiom reports. [Verification.txt](Verification.txt) records the run with the pinned Lean binary and matching mathlib release, using compiled dependencies on `LEAN_PATH`. It includes the SHA-256 digest of each of the 24 Lean inputs, including the audit file. The repository contains no precompiled project modules. To compare the distributed files with the checksums before rebuilding, run `sha256sum -c SHA256SUMS` on Linux.

For interactive use after installing dependencies, run

```sh
lake build
lake env lean -t0 -DwarningAsError=true Audit.lean
```

## Follow the finite proof

1. [Ramsey.lean](StableCompression/Ramsey.lean) proves the finite hypergraph Ramsey theorem and a recursive upper bound. [Order.lean](StableCompression/Order.lean) splits sorted sets into consecutive blocks, counts prediction tables and aligns two placements of the same sample and query. The embeddings meet at the sums of corresponding zero-based ranks. No ultrafilter argument is needed.
2. [Local.lean](StableCompression/Local.lean) and [Window.lean](StableCompression/Window.lean) let the proof use integer coordinates in the shifts. One placement of each training sample works together with any single query. This transfers the required support without increasing the finite grid size.
3. [Rows.lean](StableCompression/Rows.lean) constructs the overlapping samples. The parameter pair `(u,b)` indexes a labeled example. The learner sees `Stable.lab L (u,b)`, with the label-dependent location `Stable.loc L (u,b)`. The sample $S_i$ is `Stable.data L (Stable.rows k L i)`. [Alignment.lean](Alignment.lean) checks the exact separation inequalities, recovery of the parameter, cardinality, and the overlap lemma directly on sets of labeled examples.
4. [Counting.lean](StableCompression/Counting.lean), [Shift.lean](StableCompression/Shift.lean) and [Translate.lean](StableCompression/Translate.lean) give the bounded shifts and the single-coordinate step. [Lower.lean](StableCompression/Lower.lean) connects two oppositely labeled points.
5. [Dimension.lean](StableCompression/Dimension.lean) and [Bounds.lean](StableCompression/Bounds.lean) give the shattering characterization and common cutoff. [Main.lean](StableCompression/Main.lean) combines the results.

The remaining modules establish the labeled, pure unlabeled, teaching and proper compression bounds. Appendix C of the paper maps the proof steps to declarations. The Lean verification covers the stated finite mathematical results. The motivation, literature comparisons, asymptotic restatements and the necessary grid size derived from external work are outside that verification.

## AI assistance

The author initiated and directed an autonomous GPT-6.3 Astra run that discovered the separation. OpenAI Codex assisted with proof development, formalization and manuscript preparation. The author reviewed and edited the manuscript and has not independently verified every proof detail. See the first-page disclosure and the section on AI tools in the paper.
