# Palomar submission package

**Status: Claimed mathematical result; source-reviewed, uncompiled Lean draft.**

This directory follows fischer2025-perfect.3-fixing-taxon-extremum. It contains
the manuscript, independent Challenge, matching Solution, pinned Lean project,
Comparator configuration and formalization metadata. It is prepared for
submission/review; no external submission has been made.

## Download and extract

Download [submission.zip](submission.zip) and its
[archive checksum](submission.zip.sha256). The archive contains this question
directory, including the paper, checks, metadata, and the project in `lean/`.
[SHA256SUMS](SHA256SUMS) lists every payload file except the manifest itself;
the archive checksum also covers that manifest.

```sh
sha256sum -c submission.zip.sha256
python3 -m zipfile -e submission.zip extracted
cd extracted/vaniersel2018-leafreconstructibility.4-directed-raw-decks
sha256sum -c SHA256SUMS
cd lean
```

From the original or extracted question directory,
`python3 checks/build_submission.py` regenerates the archive and both manifests.
`python3 checks/build_submission.py --check` verifies existing archive artifacts
without writing. The standard-library builder uses fixed timestamps,
permissions, and uncompressed ZIP entries; it checks exact payload bytes,
SHA-256 hashes, and CRCs. Packaging does not execute the pending formal checks.

## Entry points

- Project path: vaniersel2018-leafreconstructibility.4-directed-raw-decks/lean
- Challenge: palomar/RawDeck/Challenge.lean
- Solution: palomar/RawDeck/Solution.lean
- Comparator: palomar/RawDeck/comparator.json
- Metadata: palomar/RawDeck/formalization.yaml
- Paper: ../docs/paper.pdf
- Lean and Mathlib: v4.37.0-rc1

Challenge imports only Mathlib. Its graph definitions are copied verbatim
from RawDeck/Defs.lean. Solution imports the proof library, never Challenge,
and proves exactly the same 13 target signatures. Intentional Challenge
placeholders are outside the proof development.

## Checks already run

From this question directory:

~~~sh
python3 checks/source_audit.py
python3 checks/raw_decks.py
python3 lean/scripts/sync_challenge_defs.py --check
~~~

Metadata passed the official v0.4 schema. The PDF was rendered and inspected.
See docs/VERIFICATION.md and the saved JSON check results.

## Remaining formal checks

The user requested a verified draft without compilation. Source review has
been performed; these commands are supplied for reviewers and were **not run**:

~~~sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RawDeck/comparator.json
~~~

The audit prints kernel-side axiom dependencies for each target. The permitted
set is propext, Classical.choice and Quot.sound. Extra dependencies, especially
sorryAx, must be resolved before claiming kernel verification. Comparator
checks the independent statements and its configuration enables NanoDa.
No success claim should be attached to these pending checks.

## Scope to retain in submission text

The theorem concerns **raw** directed deletion with indegree-one labelled
leaves. Unlabelled sinks, unary roots and parallel arcs are retained. There
are no internal (1,1) vertices initially. At least four leaves are required.
A suitable set of at most three cards determines each valid diagram, even
with multiple roots and arbitrary internal degrees. This is not an
arbitrary-three-card or three-query result.

The pruned induced-subnet variant is already false by Huber et al. (2015,
online 2014). The 2018 discussion does not fully specify a directed deletion
convention. This result resolves the stated raw analogue and must not be
presented as invalidating those published counterexamples.

## Credits

The-Anh Vu-Le directed the work; OpenAI Codex generated the proof and artifacts
with parallel source review. Metadata records this and the uncompiled status.
No independent human review or Palomar acceptance is claimed.

