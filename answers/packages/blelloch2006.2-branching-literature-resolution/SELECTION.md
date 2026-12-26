# Selection and prior-work record

Primary question: `blelloch2006.2`, in **Perfect phylogeny and character
compatibility**, theoretical, 2006. The exact catalogue request asks for the
Step 2a guessing trade-off, analogous to Lemma 8's Step 2c analysis, improving
`O(72^q + 8^q n m²)`.

The base repository revision was `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The family has 92 rows, including 76 theoretical rows. The audit inspected main,
285 open/closed PR descriptions, 306 branch names, and prior local packages.
No earlier repository result for `blelloch2006.2` was found.

Excluded earlier work: `gusfield1991.1` (PRs 9 and 23), `gusfield2002.3` (PR 50),
`vaniersel2008.2/.10` (PR 12), `gusfield2010.2` (PRs 29/37), and
`habib2013.1` (PR 80). Earlier local packages also covered `kelk2017.1`,
`hujdurovic2018.2`, and `palacios2021.1`. Explicitly parked prior directions
included `ray2019.2`, the fixed-color exponent route, and constrained persistent
phylogeny. Those were not reworked.

The older `gusfield2010.3` algorithm question was investigated first. The direct
2011 follow-up resolves it, so that literature closure was recorded and the track
moved to the 2006 branching question. The latter is also resolved in literature:
the exact promised analysis is Section 4.4 of the 2007 expanded paper. This
package documents that correction and sharpens the published recurrence itself.

A second older catalogue correction is `gusfield2002.2`: Bafna et al. (2003),
https://doi.org/10.1089/10665270360688048, gives a direct PPH approach, and
Ding, Filkov and Gusfield (2006), https://doi.org/10.1089/cmb.2006.13.522,
explicitly supplies a simple implemented deterministic linear-time algorithm.
The latter primary paper is available at
https://www.cs.ucdavis.edu/~filkov/papers/lpphfull.pdf.
These published answers are recorded in the PR description without adding
unrelated question directories.

**Classification:** Claimed for the finite recurrence results; the original
question is resolved by attributed published work. The original authors' tree
algorithm, machine runtime, and the realization of worst-case recurrence trees
by actual data are outside the new formalization.
