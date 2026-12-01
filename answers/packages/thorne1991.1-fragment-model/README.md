# The TKF92 fragment model for block indels and regional rate variation

The 1991 paper identifies large indels, inversions and rate variation depending on position and sequence context. The authors announce an upcoming model of large indels. [Thorne, Kishino and Felsenstein, p. 124](https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf#page=11) · [Original formulation on p. 115](https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf#page=2)

The sequel is *Inching toward Reality*. Pages 3–7 describe the fragment and homogeneity procedures, the heterogeneity procedure permits different substitution rates across fast and slow fragments, and the Appendix gives its recursions. Fragment boundaries are latent. One event can remove or introduce many bases, but the unit is indivisible throughout its life. On p. 15 the authors explicitly identify both inversions and local sequence context as remaining modeling questions. Hence the sequel answers one part of each of the catalogue's two questions. Miklós, Lunter and Holmes subsequently removed the immutable-fragment constraint for indels. [Thorne et al., pp. 3–8, 15–16](https://doi.org/10.1007/BF00163848) · [Miklós et al., pp. 530–531](https://doi.org/10.1093/molbev/msh043)

PR 421 concerns parameter fitting, and PR 158 concerns the indirect-alignment iteration. Neither changes the event repertoire or permits substitution rates to depend on the current word. [PR 421](https://github.com/vltanh/phylogenetics-open-questions/pull/421) · [PR 158](https://github.com/vltanh/phylogenetics-open-questions/pull/158)

## Attribution

Jeffrey Thorne, Hirohisa Kishino and Joseph Felsenstein developed the fragment model. OpenAI Codex compared the original and sequel for the Formal Phylogenetics catalogue. The package has no independent mathematical or fidelity assessment.
