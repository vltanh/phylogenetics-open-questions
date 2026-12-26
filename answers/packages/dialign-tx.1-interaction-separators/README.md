# Exact selection of DIALIGN fragments by constraint separators

This draft answers part of [dialign-tx.1](../../../questions/dialign-tx.1.json). Its exact optimizer takes a fixed library of weighted DIALIGN fragments and finds a maximum-weight consistent selection, including the same-row-pair overlap exclusion. It uses only residues appearing in the library and can exploit a narrow tree decomposition of the resulting constraint graph. For a shifted band there is a direct path decomposition whose bound is independent of sequence lengths outside the library.

The [manuscript](docs/paper.pdf) proves the reformulation, separator recurrence and band bound. A small example attains weight 8 where direct descending-weight greedy attains weight 7. The native progressive pipeline and its benchmark recovery remain open to evaluation.

Run `python checks/verify.py` for the synthetic checks. See the [verification](VERIFICATION.md) and [Palomar archive](submission.zip). The five Lean proof bodies are unfinished. Lean and Comparator were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex developed the draft, executable checks and formal statements. Amarendran R. Subramanian, Michael Kaufmann, and Burkhard Morgenstern posed the original question. Apache-2.0 applies to this package.
