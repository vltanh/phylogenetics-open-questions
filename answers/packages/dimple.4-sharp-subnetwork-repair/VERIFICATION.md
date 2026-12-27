# Verification

Run from this directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The reference projects a rooted gall as two arms, or as a set of tree clusters after hybrid loss. It uses exact rational votes, and the weighted integer ambiguity check uses a subset-sum bitset. Exhaustive comparison covers 16,650 synthetic candidate profile pairs and 27 exact distance/radius cases, with actual received records witnessing ambiguity at the claimed weight. The decoder repairs 105 weighted cases, covering 450 actually corrupted and 153 erased records. It checks 12,000 further restrictions, and one input correctable under the local majority condition beyond the uniform guarantee. [Expected counts](checks/results.json)

The Lean draft has seven finite targets for propagating trinet disagreement, exact distance, unit-budget partition, unit and weighted majority and weighted ambiguity. The abstract separates the graph witness and the external trinet reconstruction inputs as explicit hypotheses. The paper proves these graph hypotheses for the specified classes. Lean and Comparator compilation were deferred. All seven Solution proofs are unfinished.
