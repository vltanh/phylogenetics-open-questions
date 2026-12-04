# McCaskill probability reuse in MAFFT X-INS-i-scarnapair

Katoh and Toh's Implementation (p. 5) counts one McCaskill partition-function computation per input row for MAFFT scoring and two per unordered pair for structural alignment by SCARNA. For \(N\) rows this makes \(N+N(N-1)\) computations. The Conclusion (p. 12) asks to reduce this to \(N\) while retaining the quadratic pairwise work. Their review poses the same question as `katoh2008.1` on p. 294. [Katoh and Toh, BMC Bioinformatics 9:212](https://doi.org/10.1186/1471-2105-9-212), [Katoh and Toh, Briefings in Bioinformatics 9(4), pp. 286–298](https://doi.org/10.1093/bib/bbn013)

## Released implementation

The official MAFFT v7.525 source distribution with extensions, dated 13 March 2024 by its own version command, implements the reuse for `mafft-xinsi --scarnapair --mccaskill`. McCaskill is the default probability method for this command. The release archive `mafft-7.525-with-extensions-src.tgz` has SHA-256 `2876f4adc1a2de4ed206bc40896763bf208bf1a02bda52f8bfdd91cf52d73e4a`. The changelog entry for v6.603 (2 July 2008) establishes that MAFFT began bundling MXSCARNA for this purpose by that release. The exact reuse path below is established for the pinned v7.525 source. [Official source release](https://mafft.cbrc.jp/alignment/software/source.html), [MAFFT changelog](https://mafft.cbrc.jp/alignment/software/changelog.html), [Katoh and Standley, Table 1](https://doi.org/10.1093/molbev/mst010)

1. **Produce one block per row.** `core/mafft.tmpl` (lines 108–119, 505–507, 861–864, and 2514–2519) calls `mccaskillwrap -s` to create `hat4`. The serial loop and threaded worker in `core/mccaskillwrap.c` (97–145 and 347–390) run `mxscarnamod -m -writebpp` once per nonempty row, writing blocks in input order. In this mode `Main.cc` (156–174, 1067–1075) calls the writer in `BPPMatrix.hpp` (57–74), which runs the partition-function recurrence once on the supplied sequence. `mccaskillwrap.c` (21–70) drops entries below 0.01 and writes each retained off-diagonal pair once.
2. **Read two blocks per pair.** The active `tbfast` branch in `core/mafft.tmpl` (2551–2556) passes `-s` to its embedded pair driver. `core/tbfast.c` (165–193 and 2173–2179) dispatches the embedded `pairlocalalign` call. `core/pairlocalalign.c` loads `hat4` into input-indexed blocks before the pair loops (1555–1569 and 2571–2579). Its pair calls pass `bpp[i]` and `bpp[j]` (2263–2266 and 2890–2893). The pair wrapper copies these blocks to `_bpp` in the same order as the two sequences and runs `mxscarnamod -readbpp` (1395–1467). `Main.cc` (416–424 and 1067–1075) selects the reader in `BPPMatrix.hpp` (30–37 and 76–114). The reader restores the entries into the two matrices without running the partition-function recurrence.
3. **Use the shared blocks for MAFFT scoring.** The same `hat4` is available to `tbfast` and `dvtditr` for downstream structural scoring (`core/tbfast.c`, 3325 ff., and `core/dvtditr.c`, 719–739). The batch contains the only McCaskill computations for this option.

For \(N\) nonempty input rows of length at most \(L\), the \(N\) cubic folds cost \(O(NL^3)\). Reading a pair's probabilities and reconstructing its two matrices takes \(O(L^2)\) per pair. The MXSCARNA paper gives quadratic costs for its pairwise sequence and stem-component alignment. In the MAFFT integration, each MXSCARNA alignment invocation has two sequences, so the loop over third sequences in the standalone program's probability-consistency transformation has no contributions (`Main.cc`, 1437–1511). With the original X-INS-i paper's \(O(N^2L^2)\) allowance for progressive alignment and refinement, the total is \(O(NL^3+N^2L^2)\). This uses the papers' alignment-stage cost model and the released probability threshold and stem settings. The historical 6.516 executable's exact alignment output is a separate comparison, since its internally produced probabilities and tie decisions would also have to match. [Tabei et al., MXSCARNA, Time and memory, p. 13](https://doi.org/10.1186/1471-2105-9-33), [Tabei et al., SCARNA, Methods](https://doi.org/10.1093/bioinformatics/btl177), [Katoh and Toh, Implementation, p. 5](https://doi.org/10.1186/1471-2105-9-212)

## Reproduction

Download the pinned release archive to a scratch directory and verify its SHA-256. After extracting it, run the following from its top-level directory, with `prefix` set to an absolute private installation path. GNU99 is explicit for compatibility with newer GCC versions.

```sh
make -C core CFLAGS='-O3 -std=gnu99' PREFIX="$prefix" install
make -C extensions PREFIX="$prefix" install
```

Run the check below from this answer package with `scratch` set to a writable scratch directory. It adds a transparent trace wrapper in a short-lived directory. Each original invocation receives the same arguments and writes to the same files.

```sh
python checks/trace_mxscarna.py "$prefix" "$scratch"
```

On the pinned release, the six runs with \(N\in\{2,4,6\}\) and `--thread 0` or `--thread 2` issued \((2,1)\), \((4,6)\), and \((6,15)\) fold and pair-read calls respectively in each execution mode. The check verifies returned sequences, pair multiplicities, and both thresholded matrix blocks passed to every pair. The six-row cases include two identical input records. The counts corroborate the released source path and are independent of any elapsed-time measurement.
