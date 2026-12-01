# Orderly split bases through eleven taxa

**Partial · bordewich2020.17.** The journal version of Moulton and Spillner's open question asks whether orderliness characterizes maximum circular split systems among all cut-metric bases for every n ≥ 5. Their Proposition 2 treats five taxa and their Theorem 3 treats maximum flat systems. Their discussion identifies a four-taxon exception. [Dagstuhl Problem 4, p. 140](https://doi.org/10.4230/DagRep.9.10.134) · [Order Distances and Split Systems](https://doi.org/10.1007/s11083-021-09579-y)

The manuscript proves the unrestricted-size-of-basis characterization for six through eleven taxa by independently checked propositional refutations. At every size, a noncircular orderly independent system must include all three pairings of four fixed nonempty blocks, and the smallest and largest block sizes have product at most the other two sizes' product. Orderliness of a listed system belongs to coNP, with an explicit integral witness bound for failure that retains ties. The nonconstant Walsh character cuts furnish orderly noncircular independent systems of unbounded size below maximum rank. The conjecture remains unresolved for arbitrary bases on twelve or more taxa.

[TeX](docs/paper.tex) · [Four-page PDF](docs/paper.pdf) · [Lean definitions](lean/OrderlySplits/Defs.lean) · [Lean targets](lean/OrderlySplits/Results.lean) · [Palomar metadata](lean/palomar/OrderlySplits/formalization.yaml)

## Reproducing the finite proof

We ran Python-SAT 1.9.dev25 with its Glucose 4 backend and DRAT-trim at commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. For each n from 5 through 11 the generator emits the necessary-condition CNF, obtains the solver's proof and calls the independent checker with its RUP-only flag. The maximum proof is about 681 MiB in ASCII. The package stores the generator and digests. [Certificate checksums](checks/certificates.tsv) · [Checker source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

With the Python dependency installed and a compiled DRAT-trim executable, run the following from this directory, substituting the executable's actual path.

```bash
for n in 5 6 7 8 9 10 11
do
  python checks/certify.py "$n" --work "$HOME/.local/state/agent-scratch/orderly-replay" --checker /path/to/drat-trim || exit 1
done
python checks/verify.py
```

The CNFs ranged from 568 to 2,317,306 clauses, and each received a verified refutation. The separate direct check enumerated all 3,003 five-taxon systems of basis cardinality, tested 3,584 cardinality-counter assignments and reconstructed 99 character-weight order distances by Fourier inversion. The PDF built, and metadata, schema, static source-layout and shared-definition synchronization checks passed.

All ten draft Lean implementation proofs are marked `sorry`. The external refutations have not been imported into Lean. Lean compilation, kernel audit, Comparator, registry submission and human peer review are pending.
