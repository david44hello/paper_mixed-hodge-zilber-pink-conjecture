# Cryptographic Timestamp Proof — paper_mixed-hodge-zilber-pink-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mixed-hodge-zilber-pink-conjecture (v4)`
- **Proof Package Generated:** `2026-12-27 08:40:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `49d8f9aa77016e6e5c97b108ce0b4d4e19ef9e34d97a91b4478b5e9c6d0b456f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 08:40:23 UTC** (signed by DigiCert, serial `0xFF898B66EC733FAA5F74CD8D9EE0B8B3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 08:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mixed_hodge_zilber_pink_conjecture_v4.pdf` | 590,470 | `5ae1a4e8f3e46c665b9ebaf26ae42b49c3ecbdd8cfcb82103545968e2d1bdf61` |
| `mixed_hodge_zilber_pink_conjecture_v4.tex` | 107,390 | `15b235486949c015f889ebf507301e9d37fc55eaed1fde4a0fb002c914951b9d` |
| `mixed_hodge_zilber_pink_conjecture_v4_source.zip` | 37,537 | `d77c3ceeea361113b8cffe576a23360f5a05acf6a1b020588b3fa87fdeb21f41` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `49d8f9aa77016e6e5c97b108ce0b4d4e19ef9e34d97a91b4478b5e9c6d0b456f`) at **`2026-12-27 08:40:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mixed_hodge_zilber_pink_conjecture_v4.pdf.tsr` certifies `mixed_hodge_zilber_pink_conjecture_v4.pdf` (SHA-256 `5ae1a4e8f3e46c665b9ebaf26ae42b49c3ecbdd8cfcb82103545968e2d1bdf61`) at **`2026-12-27 08:40:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `49d8f9aa77016e6e5c97b108ce0b4d4e19ef9e34d97a91b4478b5e9c6d0b456f`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mixed_hodge_zilber_pink_conjecture_v4.pdf.ots` certifies `mixed_hodge_zilber_pink_conjecture_v4.pdf` (SHA-256 `5ae1a4e8f3e46c665b9ebaf26ae42b49c3ecbdd8cfcb82103545968e2d1bdf61`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679703
- **GitHub:** https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679703`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mixed_hodge_zilber_pink_conjecture_v4.pdf` and `mixed_hodge_zilber_pink_conjecture_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
