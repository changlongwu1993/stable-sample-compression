# Lean supplement for An Exponential Separation Between Stable and Unrestricted Sample Compression

## Reading the statements

Start with `Paper.lean`. It defines the grid, data, threshold class, stability, unrestricted compression, shattering and teaching. It then proves the correspondence with the predicates used in the proofs. The paper uses zero-based indices for coordinates and slots, just as in `Fin`. The rank of a point in a sorted set starts at one. A predictor is a predicate on grid points. Fitting means equivalence with the Boolean label being true.

* **Theorem 1** is `Paper.separation`. A single cutoff works simultaneously for all larger side lengths, all support sizes, all prediction rules and all message types. The conclusion `Paper.Bounds` consists of three exact natural-number inequalities.
* **Theorem 2** is `Paper.grid`. Its only hypothesis is `2*k*k+k < M`. It covers zero and one as well.
* **Stability** is equality of the reconstructed functions on the full grid. `Paper.messages_iff` proves the support characterization for every nonempty message type. The impossibility statements quantify even over the empty type, which admits no encoder.
* **Companion results** appear in `Paper.shattering`, `Paper.labeled`, `Paper.unlabeled`, `Paper.teaching` and `Paper.proper`.

The companion file `Alignment.lean` checks cross-containment, the proper encoder and decoder formulation, the number of immovable coordinates, the scope of the row example, the central binomial estimates and the result between consecutive central binomial coefficients. In particular, `Alignment.rows_alone` permits the same predictor on all subsets of the constructed rows. The lower bound requires the reduction to an order-invariant rule.

The core proofs lie in the namespace `Stable`. No executable bound on the grid side length is extracted. The fourth-root rate is an elementary consequence of the proved inequality `4^d ≤ 144*d*k^4`. The scope of the code is the mathematical results on the grid. It does not include the introductory statistical motivation or comparisons to external literature.

## Reproducing the check

The project uses Lean 4.19.0 with mathlib v4.19.0, Git and Python 3.9 or newer. With elan installed, run the following in the directory containing this file.

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

The first two commands require access to the dependencies. The Python standard library suffices for the checker. The final line of a successful run is

```text
PASS all 20 project modules and 33 axiom audits.
```

The script builds 17 proof modules, the umbrella module, `Paper.lean` and `Alignment.lean` in order. It prepends a fresh temporary output directory to the Lean search path and invokes Lean with warnings treated as errors. It runs `Audit.lean` separately, verifies the list of axiom reports and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the SHA-256 digest of every local Lean source file. The file `Verification.txt` records the check on the distributed sources. That run used the pinned Lean binary and the matching mathlib release with compiled dependencies supplied through `LEAN_PATH`. The files in this archive are source files and a log. No precompiled project modules are required.

For interactive work in an editor, the three Lake targets are `StableCompression`, `Paper` and `Alignment`. After downloading dependencies, the following commands build the targets and display the statements directly.

```sh
lake build
lake env lean -t0 -DwarningAsError=true Audit.lean
```

## Proof organization

| Paper | Files under `StableCompression/` |
| --- | --- |
| Rules, supports and pullback to the natural numbers | `Basic.lean` |
| Order invariance on the integers | `Order.lean` |
| Overlap and common predictor | `Rows.lean` |
| Bounded motions and a gap in the levels | `Counting.lean` |
| Two translated copies and the single-coordinate step | `Shift.lean`, `Translate.lean` |
| Opposite labels and the finite grid lower bound | `Lower.lean` |
| Exact shattering and uniform quantitative bounds | `Dimension.lean`, `Bounds.lean` |
| Labeled records and pure unlabeled records | `Schemes.lean`, `Table.lean`, `Marks.lean`, `Packet.lean`, `Pure.lean` |
| Teaching and proper stability | `Teaching.lean`, `Proper.lean` |
| Scheme equivalence and combined statement | `Main.lean` |
