# Dense triplet consistency at level one

Question `jansson2006-level1.1` asks for a faster construction from dense rooted triplets. Jansson, Nguyen and Sung give the requested cubic-time construction in Theorem 6. The manuscript adds a matching randomized cell-query lower bound, even when the input table contains one resolution per triple and the negative input differs in a single entry from a known positive baseline.

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Evidence and remaining proofs](docs/REPORT.md) · [Sources](docs/CREDITS.md)

Run `python3 checks/verify.py` to enumerate all five-leaf level-one display profiles and check the planted obstructions. The Lean project lives in `lean/`. Its standalone Palomar source package contains the challenge, solution, comparator configuration and alignment in `lean/palomar/TripletQueries/`. Six result proofs are unfinished. Lean compilation is deferred.
