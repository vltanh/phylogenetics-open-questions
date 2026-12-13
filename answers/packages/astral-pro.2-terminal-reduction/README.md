# Terminal reduction and a GDL consistency certificate for ASTRAL-Pro

This draft advances [astral-pro.2](../../../questions/astral-pro.2.json). Native ASTRAL-Pro rooting, tags and per-locus quartet classes are invariant, for a family containing distinct species, under expanding a pendant gene leaf into a subtree of copies from that species, with rootings matched by contraction. Under pure GDL, terminal branches thus affect the score through per-entry survival probabilities. The draft gives one consistency certificate that depends only on ancestral branches and a sharper one that uses the terminal survival probabilities. Both allow genuinely incorrect inferred tags. Arbitrary ancestral rates and lengths remain open.

The reference command uses Python 3.10 or later. Each species leaf in its JSON input has a taxon name and a survival probability. Each bifurcation has a two-element `children` list and the no-duplication and no-loss probabilities on its incoming ancestral edge. The outermost bifurcation uses those probabilities for the stem. Omitted probabilities are one. Use rational strings for exact arithmetic. The following example uses a balanced species tree.

```json
{
  "children": [
    {"no_duplication":"999/1000","no_loss":"999/1000","children":[
      {"taxon":"a","survival":"1/101"},{"taxon":"b","survival":"1/101"}]},
    {"no_duplication":"999/1000","no_loss":"999/1000","children":[
      {"taxon":"c","survival":"1/101"},{"taxon":"d","survival":"1/101"}]}
  ]
}
```

Run `python -B code/run.py tree.json`. The command reports each quartet's terminal-independent coefficient and its survival-sensitive lower margin. A strictly positive lower margin for every quartet certifies consistency of the source objective under the stated model. The example has $\lambda=\mu=1$ and terminal lengths 100. The terminal-independent coefficient exceeds 0.94, while the unconditioned margin is of order $10^{-8}$.

See the [manuscript](docs/paper.pdf), [source audit](RESEARCH_NOTE.md), [verification record](VERIFICATION.md), [Palomar source archive](palomar-source.zip) and [checksum](palomar-source.sha256). The-Anh Vu-Le directed the work. The Lean model specifies the ancestral coupling and independent terminal thinning. Pendant expansion and the simultaneous sampling bound have proof placeholders.
