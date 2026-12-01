# Prepared Palomar package

The package covers the partial result for `cummings2026.1`. Download the
[refreshed source archive](source.zip) for the integrated proof. Its Lake
project is at `lean/`, metadata at `lean/formalization.yaml`, and Comparator
configuration at `lean/palomar/TwoCycleChains/comparator.json`.

The [manifest](manifest.json) records the original source revision and hashes
for the refreshed archive and its members. Run
`sha256sum -c source-files.sha256` from the extracted archive directory with
the [source file manifest](source-files.sha256) beside the sources.
`sha256sum -c SHA256SUMS` checks the files in this delivery directory.

The pinned Lean build and local axiom audit passed for all 43 Solution
targets. [Verification record](verification.json)
