# Certified parallel batches for FSA sequence annealing

This package gives an exact parallel algorithm for the greedy annealing
stage in [fsa.2](../../../questions/fsa.2.json). It keeps the priority of
Fast Statistical Alignment (FSA), including dynamic reweighting, and
preserves the serial contractions under a fixed tie rule. The reference
implementation can run parallel snapshot scoring and reachability
searches in worker processes. It contracts certified batches on a
shared immutable round snapshot.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) with the supplement and implementation
  locations used to match the native scoring
- [Prototype](code/anneal.py) and [verification record](VERIFICATION.md)
- [Pinned standalone Palomar package](palomar-source.zip) and
  [checksum](palomar-source.sha256)

Run the standard-library verifier with Python 3.10 or later.

    python -B checks/verify.py

The result applies to exact weights and a fixed deterministic tie
rule for the greedy stage. Native heap tie behavior, floating-point
rounding, and post-annealing refinement lie outside the result.
Lean verifies the graph and priority lemmas and conditional greedy
selection. The manuscript proves that a certified batch satisfies the
residual conditions and yields the simultaneous partition update.

The-Anh Vu-Le directed the work. OpenAI Codex developed the mathematics,
software, checks and draft formalization. Robert K. Bradley and coauthors
posed the parallelization question and developed FSA. Ariel Schwartz
and Lior Pachter developed the original sequence-annealing procedure.
