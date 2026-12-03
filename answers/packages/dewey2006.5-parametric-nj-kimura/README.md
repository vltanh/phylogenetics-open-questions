# Certified parametric neighbor joining with corrected distances

For `dewey2006.5`, the draft extends the published parametric neighbor-joining workflow to the Kimura two- and three-substitution-type corrections. A common lexicographic rule for score ties makes each selected tuple of pair summaries correspond to a vertex of the Minkowski sum. Linear conditions determine which vertices remain possible in a restricted score region.

The exact implementation traces a rational score line and reports every open cell and boundary point. It compares corrected NJ scores using powers of integers and certified rational log intervals. Exact ties are detected without rounding a distance matrix. It reports correction failures explicitly when a pair has no aligned sites or a nonpositive log argument.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean map](docs/theorem-map.tsv) · [Pinned Palomar archive](submission/palomar-submission.tar.gz)

## Existing evidence

Dewey et al. define the JC distance function and propose parametric reconstruction on pp. 0612–0614. Dewey's dissertation, Chapter 5, carries out the proposed NJ construction with uncorrected mismatch fractions. Its four-species intron example uses six pair polytopes and 907 Minkowski-sum vertices. The top four vertices under the dissertation's sampled parameter weights induce all three unrooted guide trees. The draft credits that reconstruction and adds exact tests for corrected models and restricted scores. [Original paper](https://doi.org/10.1371/journal.pcbi.0020073) · [Dewey dissertation](https://eecs.berkeley.edu/Pubs/TechRpts/2006/EECS-2006-104.pdf#page=78)

The repository and all-state PR search covered the stable ID, parametric phylogeny, Minkowski, and alignment polytopes. PR #591 concerns a distinct local alignment score-envelope problem. The draft uses the established Kimura corrections and cites earlier work on succinct products of powers for exact equality handling. [PR #591](https://github.com/vltanh/phylogenetics-open-questions/pull/591) · [Kimura 1980](https://doi.org/10.1007/BF01731581) · [Kimura 1981](https://doi.org/10.1073/pnas.78.1.454) · [Products of powers](https://arxiv.org/abs/1304.5429)

## Reproduce

```sh
python3 -B checks/parametric.py checks/quartet.json --model K80
python3 -B checks/verify.py
```

The program accepts short raw DNA rows or supplied summary sets for pairs in lexicographic taxon order. Each summary has six counts in this order: exact matches, substitutions of XOR types 1, 2 and 3, gap letters, and gap runs. Type 2 is the transition category. The affine score uses an offset and direction with those same six coordinates. Larger inputs can use precomputed summaries. The output gives split masks and ordered NJ joins.

The independent checks cover 368 power comparisons, 144 complete NJ runs using a different exact representation, and 28,850 rational score witnesses. The quartet fixture has a topology at an isolated parameter boundary that differs from both neighboring intervals. A separate case distinguishes K81 from JC and K80 under the same alignment scores.

The draft provides the finite-set geometry for arbitrary score dimension and an executable rational-line sweep. Genome-scale corrected benchmarks and posterior reweighting for the new cells remain open. The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Eight Lean proofs are unfinished, with compilation and Comparator deferred.

Colin Dewey, Peter Huggins, Kevin Woods, Bernd Sturmfels and Lior Pachter posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical draft, prototype, checks and Lean statements.
