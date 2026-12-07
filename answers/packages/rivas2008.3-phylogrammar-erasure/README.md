# Gap-extended phylogenetic grammars

This package answers [rivas2008.3](../../../questions/rivas2008.3.json).
It combines normalized single-origin tree emissions with phylo-HMMs
and phylo-SCFGs. A nullable closure sums over fully invisible emissions,
including paired emissions that disappear at both endpoints. Local
indel event counts include those invisible events, so endpoint
insertion and deletion parameters can be learned by EM.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary source audit](RESEARCH_NOTE.md)
- [Reference parser](code/parser.py), [tree pruning](code/emissions.py),
  and [verification record](VERIFICATION.md)
- [Standalone Palomar archive](palomar-source.zip) and
  [checksum](palomar-source.sha256)

The method retains the usual length exponents for fixed alignments,
and for unaligned tracks at fixed arity. It assumes a terminating
grammar whose silent system is contractive. It estimates endpoint
parameters and leaves identifiability and elapsed-time branch
composition separate. The reference code uses exact rationals,
with brackets for nonlinear nullable equations unless the exact
solution is supplied. Use `None` or the empty string for an absent symbol.

Lean verifies the nullable map, its unique fixed point and enclosing
iterates, the matrix solution of the same-span recurrence, the marked
series derivative with a summable first moment, and the EM likelihood
inequality. The manuscript establishes their relation to the projected
grammar and supplies the pruning and complexity proofs.

Run with Python 3.10 or later.

    python -B checks/verify.py

Elena Rivas and Sean R. Eddy posed the question. The-Anh Vu-Le
directed the work. OpenAI Codex developed the arguments, reference
implementation, checks and Lean proofs.
