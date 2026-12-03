# Exact parallel crossover for lattice-path alignments

This package for lopes2006.2 optimizes crossover choices on the union of two parental paths under projected affine sum-of-pairs scoring. Pair visibility is fixed by the shared endpoints, so each block's data can be summarized independently. A bounded-width dynamic program handles long gap interactions. When interactions occur only between adjacent blocks, a balanced max-plus product gives the exact optimum.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original question and prior work](docs/SOURCES.md)
- [Python implementation](checks/crossover.py) and [synthetic verification](checks/verify.py)
- [Lean alignment and unfinished proofs](docs/FORMALIZATION.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run the synthetic checks with python -B checks/verify.py. Run python -B checks/crossover.py INPUT --workers 2 on a JSON file containing an array of two alignments. Each alignment is an array of equal-width strings, using the hyphen as a gap, with both alignments decoding to the same ordered words. The CLI uses integer match and mismatch scores. The Python interface also accepts an arbitrary substitution table.

For example, the synthetic input below has a gap interaction across a middle block. The exact best child improves both parents with the default gap prices.

    [["-0--0", "0--0-", "--0--"], ["0--0-", "-0--0", "--0--"]]

The process-pool example uses local workers. The Python interface also accepts a map callback for scheduling independent tasks on other workers while preserving the input order of returned results. It studies the crossover operator within the graph-based GA. Heitor S. Lopes and Guilherme L. Moritz posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, implementation, checks and draft Lean statements.
