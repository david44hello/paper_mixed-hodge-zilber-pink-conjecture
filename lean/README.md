# Mixed Hodge Zilber–Pink, Typical Intersections, and Griffiths Groups — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture).

This Lean 4 library formalizes 38 mapped declarations covering all 16 numbered results and Section 1.2 of the paper: 29 conditional deductions from explicit hypothesis structures (covering every main theorem, lemma, proposition, and corollary without custom axioms), 8 direct mathematical results proved from Mathlib (including the Section 1.2 irrational-parameter `2 × 2` matrix theorem, unitary congruence to a diagonal matrix and the Section 7.1 general Hermitian Jordan triple-product hyperplane obstruction for `g ≥ 3`, the concrete blowup numerical table, algebraic idempotence of the symmetric-fifth projector `Π_E`, the Section 8.2 primitive-cube binomial identity, and the eigenvalue trace-rank bound), and 1 abstract consistency witness across 14 nonemptiness clauses. Because Mathlib does not yet formalize variations of mixed Hodge structure, period domains, Chow forms, Ceresa cycles, or Griffiths groups, the geometric realizations, external comparison theorems, pure adjoint lifting inputs, Hodge-locus algebraicity, and Rudd's family nonvanishing (with its cited computer-assisted calculation at 23) enter openly as explicit structure parameters.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guide to the proofs, assumptions, unformalized geometric bridges, and verification checks.

## How to verify

Install Lean 4 (`elan`) matching `lean-toolchain`, then run:

```bash
./scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
