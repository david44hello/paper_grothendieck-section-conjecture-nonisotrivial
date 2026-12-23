# Cryptographic Timestamp Proof — paper_grothendieck-section-conjecture-nonisotrivial (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grothendieck-section-conjecture-nonisotrivial (v2)`
- **Proof Package Generated:** `2026-12-23 09:11:50 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e52d7a49b800e12bb5f49a0d8bc94be3936e64679c04dd3866939ad55fa6073d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:11:48 UTC** (signed by DigiCert, serial `0x39F2C8A9FE13C84FF8C7FD6DDC9485D9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grothendieck_sc_nonisotrivial_v2_frozen.pdf` | 792,604 | `3a066b42f0ee6e197c7870cb2b5b3e087051efd5c82842f651df7bfd93986434` |
| `grothendieck_sc_nonisotrivial_v2.tex` | 142,843 | `9ff607915a1fc3f504f3072fd3e54dd6fc09bcbee6329f0d3e195c6b81827b33` |
| `grothendieck_sc_nonisotrivial_v2_source.zip` | 133,885 | `930841155e05ebf2c1b98b16f95779a6ef48db54122ed1b3cd4fafc496e260ab` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e52d7a49b800e12bb5f49a0d8bc94be3936e64679c04dd3866939ad55fa6073d`) at **`2026-12-23 09:11:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grothendieck_sc_nonisotrivial_v2_frozen.pdf.tsr` certifies `grothendieck_sc_nonisotrivial_v2_frozen.pdf` (SHA-256 `3a066b42f0ee6e197c7870cb2b5b3e087051efd5c82842f651df7bfd93986434`) at **`2026-12-23 09:11:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e52d7a49b800e12bb5f49a0d8bc94be3936e64679c04dd3866939ad55fa6073d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grothendieck_sc_nonisotrivial_v2_frozen.pdf.ots` certifies `grothendieck_sc_nonisotrivial_v2_frozen.pdf` (SHA-256 `3a066b42f0ee6e197c7870cb2b5b3e087051efd5c82842f651df7bfd93986434`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558845
- **GitHub:** https://github.com/david44hello/paper_grothendieck-section-conjecture-nonisotrivial/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558845`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_grothendieck-section-conjecture-nonisotrivial/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_grothendieck-section-conjecture-nonisotrivial`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grothendieck-section-conjecture-nonisotrivial (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grothendieck_sc_nonisotrivial_v2_frozen.pdf` and `grothendieck_sc_nonisotrivial_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
