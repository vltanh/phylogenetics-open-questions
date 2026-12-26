# Signed Breakpoint Center by ordered cut compression

This algorithm guesses the center's distance from a reference and branches on missing edits until all monotone constraints hold. The terminal completion test compresses the available cut positions while preserving their relative order. This gives an exact decision and witness algorithm in $2^{O(d\log(d+2))}\operatorname{poly}(n,k)$ time for Gramm's signed fixed-end model. [Original question](https://d-nb.info/973911271/34#page=149) · [Manuscript](docs/paper.tex)

The [minimum-distance completion variant](../../../gramm2003-consensus.19-breakpoint-center-fpt-pr-518/README.md) shares the signed cut-relocation argument. That variant instead uses the completion oracle at every search node and preserves singleton blocks for the unsigned extension.

The pinned build, axiom audit, and default-kernel Comparator passed all seven Lean targets. They cover the distance identity, monotone branching, terminal certificate, finite search, and abstract ordered gap placement. The manuscript proves the concrete correspondence between genome paths and cut endpoints and the runtime. The shipped Comparator configuration also enables NanoDa.

```sh
node checks/verify.js
cd lean
lake build Palomar
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BreakpointCenter/comparator.json
```

The JavaScript replay passed 2,120 brute-force comparisons. An additional test compared 99 signed instances with 12, 18, or 24 genes against complete enumeration of the radius ball around the reference.
