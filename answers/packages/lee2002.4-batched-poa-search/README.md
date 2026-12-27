# Exact batched search of prealigned partial-order graphs

This addresses [`lee2002.4`](../../../questions/lee2002.4.json), from Lee, Grasso and Sharlow's discussion of searching prealigned protein-family graphs on p. 463. The index shares affine alignment work across graphs with common predecessor structure and pools identical lists of families. It preserves each original graph's best local score, threshold hits and traceback paths. A redundant family class admits a per-query asymptotic improvement, and deciding equality of the entire score function is coNP-complete even for binary layered DAGs.

The small BAliBASE work comparison shows that most savings there come from prealignment. The extra reduction in vertices plus edges from cross-family sharing is under 0.3% in either panel. Large-database throughput, sensitivity against FASTA or PSI-BLAST and estimation of profile score vectors remain open.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean statement inventory](LEAN.md) and [standalone Palomar draft](palomar-source.zip) with [SHA-256 checksum](palomar-source.zip.sha256)
- [Exact implementation](checks/batch_poa.py), [independent checks](checks/verify.py) and [BAliBASE work comparison](checks/benchmark-results.json)

Run `python3 checks/verify.py` from this package. To replay the comparison, download the original R1–5 archive from the [University of Illinois BAliBASE mirror](https://publish.illinois.edu/msaevaluation/files/2017/07/BAliBASE_R1-5.tar_.gz) and run `python3 checks/benchmark.py PATH_TO_ARCHIVE`. The script verifies the archive hash and reads twelve named reference alignments directly, without extracting the archive to disk. It drops the first aligned row per family from the database and uses that row's ungapped sequence as a query. Retained rows keep the reference alignment columns.

The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical draft, implementation, verification and Lean statements. A separate Codex agent reviewed the path lift, partition proof, reporting bound and reduction. The manuscript credits the source authors and the earlier graph compression methods.
