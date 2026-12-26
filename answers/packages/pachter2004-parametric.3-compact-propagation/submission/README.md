# Standalone Palomar source draft

Verify with `sha256sum -c palomar-source.tar.gz.sha256`, then extract `palomar-source.tar.gz` and use its top directory as the Lake root. The archive includes the manuscript, Python verifier, Lean project and lockfile, Comparator and YAML metadata, and license.

Comparator configuration is at `palomar/CompactPropagation/comparator.json`. Seven Lean proofs remain unfinished. Lean compilation, Comparator execution and Palomar intake are deferred.
