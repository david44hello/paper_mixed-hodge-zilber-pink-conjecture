# The Mixed Hodge Zilber-Pink Conjecture Proven, Disproving a Published Density Test

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v3):**
- **Zenodo v3 DOI:** `doi:10.5281/zenodo.25587541`
- **Zenodo v2 DOI:** [https://doi.org/10.5281/zenodo.25450013](https://doi.org/10.5281/zenodo.25450013)
- **Zenodo v1 DOI:** [https://doi.org/10.5281/zenodo.25445789](https://doi.org/10.5281/zenodo.25445789)
- **Latest version DOI:** [https://doi.org/10.5281/zenodo.25445788](https://doi.org/10.5281/zenodo.25445788)
- **MathPreprints:** [https://mathpreprints.org/POSZE.ZJPBV](https://mathpreprints.org/POSZE.ZJPBV)
- **GitHub v3 tag:** [https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v3](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v3)
- **GitHub v2 tag:** [https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v2](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v2)
- **GitHub v1 tag:** [https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v1](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v1)
- **Timestamp proofs:** [https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/main/timestamps](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/main/timestamps)

## Abstract

For every admissible graded-polarizable integral variation of mixed Hodge structure on a smooth complex quasi-projective variety, we prove that the atypical Hodge locus is a finite union of special subvarieties, imposing no restriction on geometric origin or period dimension. The proof builds on recent finite-precision comparison theorems and the arithmetic realization of moving adjoint systems. Given a valid finite comparison record for a path-geometric system, we compute all optima for flag-orbit dimension minus base dimension on algebraic inputs and bound their total degree recursively for arbitrary complex inputs. We also construct a counterexample to the implication from nonempty typical locus to density under the published period-dimension test, even in weight one for an abelian scheme on a smooth projective surface, and prove a necessary and sufficient criterion for density using codimension on the base. Finally, in every genus at least three and every power of curve moduli, outside a proper closed subset the Ceresa cycles transported by arbitrary isogenies to a common abelian variety are rationally independent modulo algebraic equivalence. Over every algebraically closed field of characteristic zero, the Griffiths group of one-cycles on every abelian threefold and the symmetric fifth summand of the Griffiths group of codimension-three cycles on the fifth power of every elliptic curve have infinite rank.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v2/lean (checked with lake comparator and nanoda 0.4.32). 9 of 38 checked statements are proved unconditionally (8 direct Mathlib proofs covering the Section 1.2 irrational-parameter 2x2 matrix calculation, Proposition 3.2 punctual purity and centralizer cancellation, Theorem 7.1 general Hermitian Jordan triple-product hyperplane obstruction for g >= 3 and blowup table, Section 8 symmetric-fifth projector idempotence, and Lemma 8.2 binomial identity and eigenvalue trace-rank bound, plus 1 abstract nonemptiness witness across 14 clauses attesting formal interface consistency rather than geometric realization), and 29 (covering Section 1.2 and all 16 numbered theorems, lemmas, propositions, and corollaries) are proved from explicit hypothesis structures passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Comparison validity, ranking, candidate completeness and degree budgets, matched anchors, open pieces, blowup and local-incidence geometry, cycle and field identifications, and Rudd's cited nonvanishing at 23 remain explicit inputs including steps of this paper (Theorem 5.2 makes no computability claim), and the geometric and arithmetic proofs of the main theorems are not formalized as stated.

## Contents

- `paper/mixed_hodge_zilber_pink_conjecture_v3.pdf` — compiled preprint (v3, US Letter)
- `paper/mixed_hodge_zilber_pink_conjecture_v3.tex` — standalone LaTeX source
- `lean/` — Lean 4 formalization (38 mapped declarations at immutable tag `v2`)
- `comparator/` — independent `lake comparator` challenge file and configuration
- `timestamps/` — cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## License and Rights

The Lean 4 formalization (`lean/` and `comparator/`) is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). All rights are reserved for the preprint PDF and LaTeX source (`paper/`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:24:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
