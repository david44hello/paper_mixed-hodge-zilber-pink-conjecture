# The Mixed Hodge Zilber-Pink Conjecture Proven, Disproving a Published Density Test

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/POSZE.ZJPBV  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25679703  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25445788

## Abstract

For every admissible graded-polarizable integral variation of mixed Hodge structure on a smooth complex quasi-projective variety, we prove that the atypical Hodge locus is a finite union of special subvarieties, imposing no restriction on geometric origin or period dimension. The proof builds on recent finite-precision comparison theorems and the arithmetic realization of moving adjoint systems. Given a valid finite comparison record for a path-geometric system, we compute all optima for flag-orbit dimension minus base dimension on algebraic inputs and bound their total degree recursively for arbitrary complex inputs. We also construct a counterexample to the implication from nonempty typical locus to density under the published period-dimension test, even in weight one for an abelian scheme on a smooth projective surface, and prove a necessary and sufficient criterion for density using codimension on the base. Finally, in every genus at least three and every power of curve moduli, outside a proper closed subset the Ceresa cycles transported by arbitrary isogenies to a common abelian variety are rationally independent modulo algebraic equivalence. Over every algebraically closed field of characteristic zero, the Griffiths group of one-cycles on every abelian threefold and the symmetric fifth summand of the Griffiths group of codimension-three cycles on the fifth power of every elliptic curve have infinite rank.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/main/lean

## Contents

- `paper/mixed_hodge_zilber_pink_conjecture_v4.pdf`: the paper (v4, 24 pages).
- `paper/mixed_hodge_zilber_pink_conjecture_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:24:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:40:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981817** (`2026-12-27 08:51:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
