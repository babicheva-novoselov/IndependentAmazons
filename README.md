# Amazon chessboard graph threshold verifier

This repository contains the verification scripts and finite seed data accompanying
Tatiana Babicheva's paper *A Closed-Form Proof of the Sharp Independence Threshold
for the Amazon Chessboard Graph*.

The repository does not contain the manuscript. It contains only the code and data
needed to reproduce the finite and consistency checks referenced in the paper.

## Contents

- `finite_verification.py` — the main verifier. It checks the small-board upper-bound
  computation for `n <= 9`, verifies the finite seed permutations, and checks the
  parametric constructions on the finite ranges quoted in the paper.
- `seeds.json` — the finite seed permutations used by the verifier.
- `audit_constructs.py` — an auxiliary consistency audit. It checks the same
  constructions on a wider sample, including table-style diagonal endpoint ranges
  and boundary columns for the `n == 2 (mod 6)` constructions.
- `MANIFEST.md` — file list and checksums.
- `CITATION.cff` — citation metadata for the code repository.

The scripts use only the Python standard library.

## Quick check

Run the main verifier from the repository root:

```bash
python3 finite_verification.py
```

Expected output:

```text
finite and parametric verification passed
```

Run the auxiliary audit:

```bash
python3 audit_constructs.py
```

Expected output:

```text
extended construction and table-certificate audit passed
```

## What is being checked

For a permutation `pi` of `{0, ..., n-1}`, the scripts verify that the placement
`(i, pi[i])` is non-attacking for the amazon chessboard graph: no two pieces share
a row, column, diagonal, or knight move.

The main verifier also computes the exact independence numbers for boards
`n = 1, ..., 9` by deterministic branch and bound. For `n >= 10`, it checks the
explicit lower-bound constructions. The matching upper bound is a theorem in the
paper, not a consequence of the program.

## Reproducibility notes

The scripts are deterministic. They do not use randomness, network access, or
third-party packages. They have been kept as plain Python files so that they can
be read and run directly.

A typical run should finish quickly on a standard laptop. The auxiliary audit is
larger than the main verifier but is still intended as a lightweight consistency
check rather than a search experiment.
