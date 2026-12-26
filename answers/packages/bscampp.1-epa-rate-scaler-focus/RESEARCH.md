# Sources and reproduction

Wedell, Shen and Warnow report increased EPA-ng delta error between 2,000 and 5,000 reference tips, particularly for short reads, and ask about a numerical cause. Section II and the earlier manuscript's Fig. 1 separate the batch effect from one-by-one placement. Section VI discusses the 180,000-tip comparison. The authors report EPA-ng v0.3.8 in §IV. [Published paper](https://doi.org/10.1109/TCBBIO.2025.3562281), [earlier manuscript, §2, Fig. 1](https://www.eleanorwedell.com/assets/PDFs/WABI.pdf).

`pplacer-dc.7` concerns a distinct program and a parameter-dependent pplacer failure. [PR #1194](https://github.com/vltanh/phylogenetics-open-questions/pull/1194) addresses scalable placement in `epa-ng.2` and gives no diagnosis of this numerical mechanism. Earlier likelihood-arithmetic research identifies joint scaling as a source of underflow when category magnitudes diverge. [Izquierdo-Carrasco, Smith and Stamatakis, Numerical scaling](https://doi.org/10.1186/1471-2105-12-470).

## Source locations

- The automatic threshold is strictly greater than 2,000 tips. [Tree_Numbers.hpp, line 16](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/tree/Tree_Numbers.hpp#L16), [file_io.cpp, make_partition](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/io/file_io.cpp#L227).
- A batch's common mask can retain earlier sites where an individual query has no bases. The optimizer subsequently uses the query-specific range. [main.cpp, merged mask](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/main.cpp#L504), [Tiny_Tree.cpp, focused optimization](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/tree/Tiny_Tree.cpp#L179).
- The focus shifts the scale buffer in units of sites. The pinned rate-scaled kernel expects one integer per rate within each site. [pll_util.cpp, shift_partition_focus](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/core/pll/pll_util.cpp#L419), [libpll likelihood reconstruction](https://github.com/xflouris/libpll-2/blob/69411e4b217a3de9940c96ffccc77916702bae92/src/core_likelihood.c#L480).
- [Default sliding optimization](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/core/pll/optimize.cpp#L247) uses complementary lengths on the split edge. [Score evaluation](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/core/pll/optimize.cpp#L275) updates working partials from child buffers. [libpll](https://github.com/xflouris/libpll-2/blob/69411e4b217a3de9940c96ffccc77916702bae92/src/core_partials.c#L697) adds the available shifted child counters.
- [BSCAMPP source](https://github.com/ewedell/BSCAMPP/tree/ea75e981438d787361c50f49200b3ba52fef39ec) supplies the executable in `bscampp/tools/epa-ng` and the RNAsim-VS example under `examples/data/`. The example's query file and the held-out reference fragments are separate experiments.
- [Range.hpp](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/util/Range.hpp#L37) trims dashes. [Genesis](https://github.com/lczech/genesis/blob/27a8806aff4dece0348bf7c86e4d0e4d748255f0/lib/genesis/sequence/functions/codes.cpp#L304) supplies the broader gap alphabet. The [focus caller](https://github.com/pierrebarbera/epa-ng/blob/cff6a476ae2a7183d1b46a9000fb64c2878d322d/src/core/pll/pll_util.hpp#L60) negates an unsigned start. For every offset from 0 through 1689 the tested GNU C++14 conversion satisfies `static_cast<int>(-b) == -static_cast<int>(b)` for `std::size_t b`. [libpll allocation](https://github.com/xflouris/libpll-2/blob/69411e4b217a3de9940c96ffccc77916702bae92/src/pll.c#L556) omits tip buffers in pattern-tip mode. The stride comparison does not establish portable pointer semantics.

## Paired run setup

Start from the pinned EPA-ng commit in the source list and initialize its submodules recursively. The recorded build used CMake 3.31.6 and GCC/G++ 16.2.1 on x86-64 Linux. Configure with `cmake -S . -B build -DCMAKE_C_FLAGS=-std=gnu17` for the older parser declarations and build `cmake --build build --target epa_module`. Save the generated binary from `bin/epa-ng`. For the second build, change the scaler pointer increment within `shift_partition_focus` to multiply its signed offset by the stride below. Rebuild with the same flags.

```cpp
const int stride = (partition->attributes & PLL_ATTRIB_RATE_SCALERS)
    ? static_cast<int>(partition->rate_cats) : 1;
// Within the existing scale-buffer loop
partition->scale_buffer[i] += offset * stride;
```

## Experiment replay

Use Python 3.14 with assertions enabled. The saved observations use CPython 3.14.10 and DendroPy 5.0.8. Use a disk-backed directory with enough room for the reference files, set `TMPDIR` to its absolute path and run from this package. Set `stock` and `stride` to the two builds and `bscampp` to the pinned BSCAMPP directory. The input digests and source commits are in [observations.json](checks/observations.json). Use fresh paths for the outputs.

```sh
data="$bscampp/examples/data"
python3 -B checks/paired.py "$stock" "$stride" "$bscampp/bscampp/tools/epa-ng" "$data" "$TMPDIR/paired.json"
python3 -B checks/verify.py "$TMPDIR/paired.json"
python3 -B checks/heldout.py "$stock" "$stride" "$data" "$TMPDIR/placements"
python3 -B checks/graft.py "$data" "$TMPDIR/placements"
```

The [paired driver](checks/paired.py) generates synthetic inputs and reads the selected edge, log score and likelihood weight from each jplace file. The synthetic runs use a single worker, exhaustive candidates and `GTR+G4{0.5}`. The original and stride builds use each of `auto`, `on` and `off`. The distributed executable uses automatic scaling. The public data use the supplied model and default prescoring, with three threads on the short batch and its first singleton control and one thread per process for the complete file and its singletons. The optional `--jobs` argument controls concurrent singleton processes, which require substantial memory. The comparison with saved values is exact at twelve printed decimal places on the recorded platform. Different floating-point environments can change last digits or break ties differently.

The [score check](checks/verify.py) regenerates the equal-length cherries in each synthetic reference, enumerates mismatch frequencies and computes the upper bound in Section 4.1 of the paper. The count excludes one possible disrupted pair per site. No fitted rate matrix or optimized branch length enters the bound.

The [deletion experiment](checks/heldout.py) shuffles sorted labels, keeps 150 ungapped bases per query and evaluates nested backbones at fixed model parameters using three threads and default prescoring. The reference evaluation topology and the FastTree topology have identical unrooted splits on the selected backbone. The checker compares directed split sides after insertion against the restriction of the evaluation tree to the backbone plus that query. The checker recovers the unique target side represented both with and without the query. It compares the direct set difference to the containment formula and bounds the loss change by the distance between attachment sides. The [independent calculation](checks/graft.py) reads the jplace edge tokens, grafts each leaf and compares the resulting trees with DendroPy. It checks the same per-query [errors](checks/heldout.json). Each treatment and its control use the same inputs and candidate policy. These data measure a possible cause of increasing mean delta error in a controlled design. Section VII of the [published paper](https://doi.org/10.1109/TCBBIO.2025.3562281) identifies dataset sources. The paired runs do not reconstruct the original sampled trees, query batches, model estimates or candidate sets.
