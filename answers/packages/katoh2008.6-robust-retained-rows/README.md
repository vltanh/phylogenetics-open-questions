# Retaining suspect alignment rows with certified profile matches

The fixed-backbone method retains every query and residue. It computes exact worst-case omission regrets against a fixed nominal affine placement over all corrections within a specified Hamming radius. Negative regret certifies a match in every optimal placement at that radius, including comparison with a no-homology rejection option. All other residues appear in private columns. Adding a query never changes the placements of existing queries relative to the backbone.

The paper's algorithm and executable are independent of PR #1670. That PR addresses the neighboring row-and-position selection question using a supplied probability ensemble. This package instead retains all positions and certifies conditional score stability under bounded letter changes. MAFFT \`--addfragments\` and UPP provide fixed-backbone precedents, and MAFFT's variable scoring matrix controls over-alignment in globally homologous input with local disruptions. The package adds an explicit adversarial-score certificate. [Katoh and Toh, p. 295](https://doi.org/10.1093/bib/bbn013), [MAFFT fragment addition](https://doi.org/10.1093/bioinformatics/bts578), [UPP](https://doi.org/10.1186/s13059-015-0688-z), [Variable scoring matrix](https://doi.org/10.1093/bioinformatics/btw108), [Neighboring PR #1670](https://github.com/vltanh/phylogenetics-open-questions/pull/1670)

## Reproduce

The Python implementation uses the standard library and expects a trusted aligned FASTA backbone and an ungapped query FASTA file. For example, use a fixed alphabet, one allowed letter correction, and opt in to the JSON report.

\`\`\`sh
python code/add_retained.py backbone.fa queries.fa --alphabet ACGT --radius 1 \
  --report anchors.json > with_queries.fa
python checks/verify.py
\`\`\`

The JSON records zero-based coordinates on the query and original backbone, and stores exact rational score differences as strings. The optional scoring flags set the identity/mismatch values, the affine gap costs and the rejection threshold. The same alphabet and backbone must be used when comparing placements across input sets. The supplied score and radius define the certification target. Native MAFFT is one possible source for the initial trusted backbone.

The exhaustive check independently enumerates corrected strings and all affine paths in 440 instances. It also verifies a conservative-certificate witness at positive radius, keeps all rows and residues in a synthetic fragment/corruption/decoy example, and checks restriction after removing a query. The fixed reference can fail to certify a match that is nevertheless universal at positive radius, while the zero-budget test is exact. De novo trusted-backbone inference, true homology of high-scoring unrelated sequences, and length-changing mistranslations remain open here.

## Formalization

The [paper](docs/paper.pdf) and TeX source accompany a draft Lean project and [standalone Palomar ZIP](submission.zip) pinned to Lean 4.37.0-rc1 and Mathlib revision \`31ce06eaadf4a200c0e1407c5f10953cf606b8f8\`. Challenge and Solution specify the finite budgeted path decomposition, strict negative-regret certificate, zero-budget characterization, and overlay restriction. Three Solution proof placeholders remain. The positive-budget witness, runtime accounting, and full FASTA outputs are checked outside Lean. Lean and Comparator builds are deferred.
