# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution are specified by the following comparison configurations.

- `lean/palomar/Unrooted/comparator.json`

Lean represents arbitrary-degree trees by rooted branches and views from a leaf to a marked edge. It constructs both views of the separating configuration, proves the coefficient comparisons and the positive reversal for a finite family of views with the indicated marked and pendant entries. The common-neighbour identity uses the shared coefficients off the pendants. Translating labelled graphs to these configurations and the graph enumeration are manuscript and executable arguments.

The [archive](source.tar.gz) includes the [source manifest](SHA256SUMS). Check [the digest](ARCHIVE_SHA256) in this directory with `sha256sum -c ARCHIVE_SHA256`.
