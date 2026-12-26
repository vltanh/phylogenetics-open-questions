# Polynomial-time component bounds for perfectly compatible characters

For every fixed rational $\epsilon>0$, a character matrix admitting a perfect phylogeny has a deterministic polynomial-time construction of a tree with at most $\lfloor(2+\epsilon)(r-1)\rfloor$ components per state, where $r\ge2$ is the maximum observed arity. Constant characters admit an exact tree. The manuscript also gives state-specific bounds for arbitrary inputs. The best attainable guarantee remains open.

- [Paper](docs/paper.pdf) and [source audit](RESEARCH.md)
- [Exact synthetic checks](checks/verify.py)
- [Lean proofs](lean/ComponentApprox/Main.lean) and [Comparator metadata](lean/palomar/ComponentApprox/formalization.yaml)
- [Source archive](submission.zip) and [checksums](MANIFEST.sha256)

Run `python3 -B checks/verify.py` to check terminal shortcutting and feasible rational swap steps. Lean proves the subsequence cut inequality, quotient and traversal budget implications, swap-factor concavity, potential bounds and the arity threshold. The manuscript gives the full graph constructions, feasibility optimization, pipage rounding and polynomial runtime.
