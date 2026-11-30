# Four exact NSB Jaccards from an unmodified input stream

**Question:** `balaban2022.6` — Can all four NSB Jaccard indices be computed without replacing letters, using hashes that do not distinguish the merged letters?

**Result: Claimed.** An exact streaming algorithm answers this computational question for every finite input and every positive k. It computes the same four raw quotient-set statistics as literal replacement, including NSB's requirement to add both DNA strands **before** merging letters. No evolutionary model or probability of avoiding hash collisions is needed. The algorithm uses exact radix-3 integers.

**Formal verification: source-reviewed, uncompiled draft.** All six numbered mathematical results in the [paper](docs/paper.pdf) map to 22 Lean targets. The Challenge definitions and statements, Solution proof replay, and library agree mechanically. No solution holes or new axioms are declared. Lean compilation, kernel verification, runtime axiom inspection, Comparator and NanoDa have not been run. This is prepared material for downstream verification, not a claim of Palomar acceptance.

## What this completes

The [NSB paper](https://doi.org/10.1093/bioadv/vbac055), Section 4, proposes hashes that ignore letter distinctions as future work. Its [official implementation snapshot](https://github.com/nishatbristy007/NSB/tree/6e284f897cf48ce3f8abe0729efd3f74bd675489) constructs original k-mer arrays and separate arrays after four replacements.

The supplied implementation scans the unchanged input once per sample, keeps eight rolling integers, and inserts two orientation keys for each of the four merges AC, AG, AT and CG. It directly builds the four target sets. The original k-mer array, separately replaced encoding arrays, replaced text, and reversed input records are unnecessary. Exact target sets still consume storage; an optional SQLite backend moves them out of Python memory.

For every merge, it preserves all four cardinalities: left set, right set, intersection and union. Therefore ordinary and directional containment Jaccards are unchanged. The raw sufficient statistics can feed the source's existing correction code with the same additional parameters. The program does not itself implement chance-match correction or estimate a TK4 distance.

The mathematical additions also characterize when complementation descends to a reduced alphabet: this works for AT and CG, and fails for AC and AG. A literal one-base example shows that dropping one orientation before AC replacement changes Jaccard from 1/3 to 1. The algorithm retains both orientations in every channel.

Generic reduced-alphabet hashing, radix encoding and MinHash are established methods. The contribution claimed here is the explicit source-compatible NSB construction and its exact guarantees, not invention of those general techniques. No biological accuracy gain, practical speedup, or randomized sketch guarantee is claimed. [SOURCE_AUDIT.md](SOURCE_AUDIT.md) records the prior literature and older questions screened out.

## Run

Python 3 and its standard library suffice; SQLite is part of standard Python builds.

```sh
python src/nsb_stream.py examples/left.fasta examples/right.fasta -k 3
python src/nsb_stream.py examples/left.fasta examples/right.fasta -k 3 --disk --cache-kib 8192
python checks/verify.py
python lean/scripts/check_sources.py
```

FASTA, FASTQ and gzip-compressed inputs are supported. Wrapped lines stay within their record; a new record or a non-ACGT character breaks windows. Wrapped FASTQ quality fields are checked for length. Duplicated reads and repeated k-mers are set duplicates, as required. The software assigns Jaccard 1 to empty/empty and reports undefined directional containment as null.

For arbitrary k, integers have O(k) bits: the rolling scan uses O(N) arithmetic updates, not O(N) constant-time bit operations. The exact set backend retains O(Uk) key bits plus object overhead. SQLite's cache option controls its page cache, not total process RSS. No fixed 64-bit collision or overflow assumption is used.

## Checks and formal boundary

The independent literal-string oracle passes:

- 21,817 exhaustive word/k cases and 200 seeded record-pair cases;
- equality after merging separately processed records;
- wrapped FASTA/FASTQ, non-ACGT resets and four malformed-input rejections;
- k=101, beyond the original fixed-width encoder range;
- five exact comparisons of the memory and SQLite backends, including k=10000 to exceed Python's decimal-string conversion limit (the disk keys use hexadecimal);
- the strand shortcut counterexample.

The formal input to `stream_exact` is an arbitrary list of literal DNA words. `exact_statistics` and `exact_jaccard` cover arbitrary finite word sets, while `rolling_forward` and `rolling_reverse` prove the arithmetic update identities. Parsing, warm-up, Python/SQLite refinement, operation counts and downstream biological corrections are outside the Lean boundary. Source review and independent executable checks cover the supplied code; no machine-verified implementation claim is made.

| Paper | Formal declarations |
| --- | --- |
| Theorem 1: exact quotient equality | `decode_digit`, `decode_injective`, `digit_surjective`, `digit_eq_iff`, `key_eq_iff` |
| Lemma 2: radix code and rolling identities | `radix_lt`, `radix_injective_same_length`, `key_injective`, `radix_append`, `rolling_forward`, `rolling_reverse` |
| Theorem 3: exact statistics and stream merging | `stats_image_injective`, `decode_projected`, `exact_statistics`, `exact_jaccard`, `mem_streamKeys`, `stream_exact`, `stream_merge` |
| Theorem 4: complement descent | `complement_descends_iff`, `which_complements_descend` |
| Proposition 5: strand shortcut fails | `strand_shortcut_counterexample` |
| Proposition 6: per-key alphabet bound | `alphabet_lower_bound` with Lemma 2 |

## Layout and downstream verification

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/paper.tex` and `docs/paper.pdf`; a pinned Lean project in `lean/`; independent `palomar/QuotientHash/Challenge.lean` and `Solution.lean`; Comparator configuration and v0.4 metadata; source audits and executable checks.

Lean and Mathlib are pinned to `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. After installing the pinned tools, downstream reviewers can run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuotientHash/comparator.json
```

The Comparator command requires the external Comparator integration and its sandbox dependencies. None of these downstream commands has been claimed as run here. The axiom audit script is provided for checking the actual dependency lists; the Comparator permits only the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex wrote the algorithm, proofs, manuscript, Lean draft and checks. The construction uses the NSB authors' exact target statistics and credits prior generic hashing work. No human peer review or source-author endorsement is claimed.
