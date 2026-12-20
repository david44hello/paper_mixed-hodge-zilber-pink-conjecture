# The Mixed Hodge Zilber-Pink Conjecture Proven, Disproving a Published Density Test

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; mathematics unchanged since `v1`, Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25450013](https://doi.org/10.5281/zenodo.25450013) · [Zenodo (`v1`): 10.5281/zenodo.25445789](https://doi.org/10.5281/zenodo.25445789) · [Latest version (Zenodo): 10.5281/zenodo.25445788](https://doi.org/10.5281/zenodo.25445788)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v2) · [`v1`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v1) · **Lean 4 formalization:** [`lean/`](lean/) (verified with `lake comparator` using `nanoda 0.4.32`, zero custom axioms; see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)) · **Cryptographic timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/main/timestamps)

[Read the v2 paper](paper/mixed_hodge_zilber_pink_conjecture_v2.pdf) · [v2 LaTeX source](paper/mixed_hodge_zilber_pink_conjecture_v2.tex) · [Lean formalization](lean/README.md)

## Abstract

For every admissible graded-polarizable integral variation of mixed Hodge structure on a smooth complex quasi-projective variety, we prove that the atypical Hodge locus is a finite union of special subvarieties, imposing no restriction on geometric origin or period dimension. The proof builds on recent finite-precision comparison theorems and the arithmetic realization of moving adjoint systems. Given a valid finite comparison record for a path-geometric system, we compute all optima for flag-orbit dimension minus base dimension on algebraic inputs and bound their total degree recursively for arbitrary complex inputs. We also construct a counterexample to the implication from nonempty typical locus to density under the published period-dimension test, even in weight one for an abelian scheme on a smooth projective surface, and prove a necessary and sufficient criterion for density using codimension on the base. Finally, in every genus at least three and every power of curve moduli, outside a proper closed subset the Ceresa cycles transported by arbitrary isogenies to a common abelian variety are rationally independent modulo algebraic equivalence. Over every algebraically closed field of characteristic zero, the Griffiths group of one-cycles on every abelian threefold and the symmetric fifth summand of the Griffiths group of codimension-three cycles on the fifth power of every elliptic curve have infinite rank. Key deductions and supporting results are verified in Lean.

## Contents

- `paper/mixed_hodge_zilber_pink_conjecture_v2.pdf` — Version `v2` preprint (24 pages, US Letter; version `v1` is preserved at tag `v1`)
- `paper/mixed_hodge_zilber_pink_conjecture_v2.tex` — Standalone LaTeX source for version `v2`
- `lean/` — Lean 4 formalization (38 mapped declarations covering all 16 numbered results and Section 1.2; zero custom axioms)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## License and Rights

The Lean 4 formalization (`lean/` and `comparator/`) is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). All rights are reserved for the preprint PDF and LaTeX source (`paper/mixed_hodge_zilber_pink_conjecture_v2.*`, and version `v1` at tag `v1`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | Manifest: [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (`2 files: PDF, source archive`) | RFC 3161 (DigiCert): `2026-12-20 09:38:48 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980909** (`2026-12-20 10:14:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:53:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980929** (`2026-12-20 13:23:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
