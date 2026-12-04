# An NNI–SPR mixing separation for short-edge Jukes–Cantor data

This draft answers the existential NNI-versus-SPR question `stefankovic2011.2`. For every number of taxa from five onward, it constructs an equal mixture of two short-edge generating trees. Both topology chains fit a single fixed-rate Jukes–Cantor tree and target the same integrated posterior. With high probability, every NNI-only chain has worst-start mixing time exponential in alignment length, while the SPR heat bath mixes in a cubic number of transitions in the number of taxa. The required alignment length depends on the number of taxa and the generating lengths.

A five-leaf weighted split certificate gives a strict NNI trap, a direct SPR exit, and strict SPR descent off the unique global optimum. A common pendant clade extends the certificate. A separate exact census through nine taxa finds a componentwise nonincreasing NNI path to every single generating topology for the leading weighted split cuts. Rapid NNI mixing for the full single-source likelihood is a distinct open question.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit and scope](docs/RESEARCH.md)
- [Exact synthetic verification](checks/verify.py), with `--pure-limit 9` for the full census
- [Palomar draft and unfinished proofs](SUBMISSION.md), [standalone package](submission.zip), [SHA-256](submission.zip.sha256)

Daniel Štefankovič and Eric Vigoda posed the comparison and proved the single-source short-edge expansion. OpenAI Codex assisted with research, proof drafting, exact checks, and Lean statements under The-Anh Vu-Le’s direction. Lean and Comparator were deferred.
