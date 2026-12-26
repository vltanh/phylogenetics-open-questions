# Combining singleton spectra under equal-input evolution

For `hendy1993.2`, the four one-versus-rest nucleotide spectra evaluate, for each even taxon set, a polynomial in the squared stationary mean of the recoded sign. Interpolating its constant term gives the product of retention probabilities on the odd cuts. Four distinct frequency-derived nodes, together with the known value at one, recover the complete edge spectrum through nine taxa in the stationary equal-input model. The two-taxon projections give the known equal-input distance without a distinctness requirement.

The original modified logarithm can fail on population spectra. On a resolved Jukes–Cantor quartet with edge retention $1/2$, its argument for the full quartet is $-3/64$ on all four channels. The replacement works on split frequencies, or on the four unnormalized conjugates with their scales when those conjugates exist.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Sources and input scope](docs/sources.md)
- [Exact-rational checker](checks/verify.py)
- [Lean draft](lean/SingletonSpectra/Core.lean) and [pinned standalone Palomar source](palomar-source.zip)
- [Credits](docs/CREDITS.md)

Run `python checks/verify.py` to compare interpolation and odd-cut products from 510 reconstructed even subsets. The checker also examines 2,340 forests, 120 pooled pair distances and the uniform quartet. Its final inverse Hadamard comparison uses floating-point logarithms. The arbitrary-tree results are proved in the manuscript. Seven Lean proofs remain unfinished, and Lean compilation and Comparator were deferred.
