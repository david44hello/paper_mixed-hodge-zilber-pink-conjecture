# Cryptographic Timestamp Proof — paper_mixed-hodge-zilber-pink-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mixed-hodge-zilber-pink-conjecture (v3)`
- **Proof Package Generated:** `2026-12-24 04:24:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `729cf3206b359f771e2a294c6043f527c544444dcf16ee356eee31352f739935`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:24:11 UTC** (signed by DigiCert, serial `0x4A01C6A6F9D401CB602EC95D346155A2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mixed_hodge_zilber_pink_conjecture_v3.pdf` | 597,638 | `ec2c931db7253399cd411af330254993ace769d012f73ad3f56fb44bbe22b139` |
| `mixed_hodge_zilber_pink_conjecture_v3.tex` | 108,305 | `c8b949b1423ef4dd9ab3d7f432edda79e57f8f7bcce107fa089589281a6194af` |
| `mixed_hodge_zilber_pink_conjecture_v3_source.zip` | 37,978 | `253b4a92d917246b628023097abaa88b601a6c2138cce5b8b9a1e3236b3d7f55` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `729cf3206b359f771e2a294c6043f527c544444dcf16ee356eee31352f739935`) at **`2026-12-24 04:24:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mixed_hodge_zilber_pink_conjecture_v3.pdf.tsr` certifies `mixed_hodge_zilber_pink_conjecture_v3.pdf` (SHA-256 `ec2c931db7253399cd411af330254993ace769d012f73ad3f56fb44bbe22b139`) at **`2026-12-24 04:24:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `729cf3206b359f771e2a294c6043f527c544444dcf16ee356eee31352f739935`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mixed_hodge_zilber_pink_conjecture_v3.pdf.ots` certifies `mixed_hodge_zilber_pink_conjecture_v3.pdf` (SHA-256 `ec2c931db7253399cd411af330254993ace769d012f73ad3f56fb44bbe22b139`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25587541
- **GitHub:** https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25587541`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mixed-hodge-zilber-pink-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mixed_hodge_zilber_pink_conjecture_v3.pdf` and `mixed_hodge_zilber_pink_conjecture_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
