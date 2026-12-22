# Cryptographic Timestamp Proof — paper_riesz-energy-homogeneous-manifolds (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_riesz-energy-homogeneous-manifolds (v2)`
- **Proof Package Generated:** `2026-12-22 20:50:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cfa7aac209258a84cb9cde184c91f8e57c5702f607425b088837bb19a3897762`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:50:25 UTC** (signed by DigiCert, serial `0xB0BF5FE22EDBDEB3F87D6B28E0AE7B85`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `riesz_energy_homogeneous_manifolds_v2.pdf` | 686,797 | `d5ca4d5b99f2bad549b3cffcd5ee9129dca78fd7f10b2e0abac31a5d077445df` |
| `riesz_energy_homogeneous_manifolds_v2.tex` | 74,614 | `d8ee309f13862d9646bdc1b84e88bb936286171a2a4e27fe37a8a3bd5e315f10` |
| `riesz_energy_homogeneous_manifolds_v2_source.zip` | 128,908 | `117baf988caf3884cfc5a03538e8492f7c3acadac5ae23a0fba0330303d2d540` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cfa7aac209258a84cb9cde184c91f8e57c5702f607425b088837bb19a3897762`) at **`2026-12-22 20:50:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `riesz_energy_homogeneous_manifolds_v2.pdf.tsr` certifies `riesz_energy_homogeneous_manifolds_v2.pdf` (SHA-256 `d5ca4d5b99f2bad549b3cffcd5ee9129dca78fd7f10b2e0abac31a5d077445df`) at **`2026-12-22 20:50:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cfa7aac209258a84cb9cde184c91f8e57c5702f607425b088837bb19a3897762`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `riesz_energy_homogeneous_manifolds_v2.pdf.ots` certifies `riesz_energy_homogeneous_manifolds_v2.pdf` (SHA-256 `d5ca4d5b99f2bad549b3cffcd5ee9129dca78fd7f10b2e0abac31a5d077445df`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542462
- **GitHub:** https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542462`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_riesz-energy-homogeneous-manifolds`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `riesz_energy_homogeneous_manifolds_v2.pdf` and `riesz_energy_homogeneous_manifolds_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
