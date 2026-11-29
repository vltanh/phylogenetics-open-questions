# Bounds on the universal quartet excess

[Draft paper](paper.pdf) · [LaTeX source](paper.tex)

The draft [Quartet consistency above the random-tree baseline](../chor2001.3-quartet-above-average/README.md) asks for the largest constant $c$ for which an integer-weighted quartet list on $n$ active taxa always admits a tree scoring at least $cn$ above the one-third baseline. The paper proves $1/147 ≤ c ≤ 1/15$, improving the earlier interval $[1/192,1/6]$. The sharp value remains open.

The lower bound is constructive. In each component the algorithm targets a two-bit Fourier block of weight two on an even number of vertices and rounds the component's excess to the available score lattice. A tree can therefore be returned in polynomial time whenever $n ≥ 147k$. A five-taxon circular arrangement of five unit votes limits the possible linear guarantee. Any tree displays at most two of these votes, giving excess $1/3$ on five taxa.

## Reproduce

~~~sh
lake exe cache get
lake build
python3 verify.py
~~~

[QuartetExcess.lean](QuartetExcess.lean) proves the target Hamming-weight and XOR-length bounds, integer rounding and summation over components, and the finite pentagon obstruction. [guarantee.py](guarantee.py) reuses the quartet transform, parity conditioning and witness rounding of the [companion solver](../chor2001.3-quartet-above-average/quartet.py). Call its certificate function with active taxa numbered consecutively and normalized three-weight vectors indexed by sorted four-tuples. [verify.py](verify.py) independently checks every complete five-taxon ballot pattern, both sides of the rounding boundary, and a set of 37 independent components. The exact span, deformation to a full quartet tree and induced-family algorithm are mathematically documented in the companion study. [Archived companion paper](https://github.com/vltanh/random-notes/blob/8ff7e9c/quartet-above-average/paper.pdf)

Two runs of pdflatex rebuild the PDF.
