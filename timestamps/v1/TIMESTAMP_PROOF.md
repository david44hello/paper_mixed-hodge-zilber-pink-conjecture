# Cryptographic Timestamp Proof — paper_mixed-hodge-zilber-pink-conjecture (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mixed-hodge-zilber-pink-conjecture (v1)`
- **Proof Package Generated:** `2026-12-20 09:38:54 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ea5f320af05c2ec12bf4c6da9a39d4cd9fa09b311f034656cffc40ab2497c8ab`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 09:38:48 UTC** (signed by DigiCert, serial `0xDC0E781B4F3A63076AE9B81CD086DC07`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 09:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mixed_hodge_zilber_pink_conjecture_v1.pdf` | 509,658 | `b9abfc42296a4d419ac30ade1a475a2039cb8b3463152555c43a1d37b75a0923` |
| `mixed_hodge_zilber_pink_conjecture_v1_source.zip` | 36,604 | `17de25e7bd4a28a4f452b20ac0ed612b1db2e7008a8711d1f4725d331a5dbbb4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ea5f320af05c2ec12bf4c6da9a39d4cd9fa09b311f034656cffc40ab2497c8ab`) at **`2026-12-20 09:38:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mixed_hodge_zilber_pink_conjecture_v1.pdf.tsr` certifies `mixed_hodge_zilber_pink_conjecture_v1.pdf` (SHA-256 `b9abfc42296a4d419ac30ade1a475a2039cb8b3463152555c43a1d37b75a0923`) at **`2026-12-20 09:38:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ea5f320af05c2ec12bf4c6da9a39d4cd9fa09b311f034656cffc40ab2497c8ab`) — **Pending Bitcoin confirmation — submitted 2026-12-20 09:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mixed_hodge_zilber_pink_conjecture_v1.pdf.ots` certifies `mixed_hodge_zilber_pink_conjecture_v1.pdf` (SHA-256 `b9abfc42296a4d419ac30ade1a475a2039cb8b3463152555c43a1d37b75a0923`) — **Pending Bitcoin confirmation — submitted 2026-12-20 09:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25445789
- **GitHub:** https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25445789`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mixed-hodge-zilber-pink-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mixed_hodge_zilber_pink_conjecture_v1.pdf` and `mixed_hodge_zilber_pink_conjecture_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
