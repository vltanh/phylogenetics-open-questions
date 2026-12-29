# Literature and repository audit

Date: 2026-11-29. Target: `evans2000.7` only.

## Repository exclusion

The parent audit inspected the bodies and titles of all 286 pull requests then
present in `vltanh/phylogenetics-open-questions`. The checked main snapshot was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. No prior question directory or PR was
found for `evans2000.7`, or for the MTP2 Shannon-information obstruction pursued
here. A local search of README, Lean and TeX files for `evans2000.7`, `MTP2`,
`information subadditivity` and `mutual information subadditivity` returned no
prior development. This is an audit of the accessible repository/PR record, not
proof that no unpushed work exists.

The repository audit did find prior work on other initially attractive questions
(including Janson–Mossel support problems), and those were excluded from this
question's work. They are not repackaged here.

## Primary literature read and distinctions

1. **Evans, Kenyon, Peres, Schulman (2000)**,
   [Broadcasting on trees and the Ising model](https://doi.org/10.1214/aoap/1019487349),
   especially Lemma 4.1 and Section 9, p. 431.
   The source already gives conditional-independence subadditivity and asks the
   broader natural-assumptions question. Its neighboring question about ordinary
   ferromagnetic Ising graphs is distinct.
2. **Abbe and Boix-Adserà (2018)**,
   [An information-percolation bound for spin synchronization on general graphs](https://arxiv.org/abs/1806.03227).
   Relevant later information bounds on general graphs, using synchronization
   and chi-squared information. This is partial contextual progress, not a
   solution of the exact finite-law Shannon question used here.
3. **Abbe and Boix-Adserà (2019)**,
   [Subadditivity beyond trees and the chi-squared mutual information](https://arxiv.org/abs/1902.02431),
   [published version](https://doi.org/10.1109/ISIT.2019.8849658).
   The model, the graph quantifiers, and the information functional must be
   distinguished from the source's fixed-law Shannon inequality. Its examples
   for asymmetric/nonuniform/general-alphabet synchronization are not this
   exchangeable binary MTP2 family.
4. **Fallat et al. (2017)**,
   [Total positivity in Markov structures](https://doi.org/10.1214/16-AOS1478),
   [full author version](https://arxiv.org/html/1510.01290v2).
   Standard MTP2 context, including association, symmetry-independent
   conditional-independence structure, and the distinction from pairwise Ising
   models. No Shannon-subadditivity claim matching our target was located.
5. **Fortuin, Kasteleyn, Ginibre (1971)**,
   [Correlation inequalities on some partially ordered sets](https://doi.org/10.1007/BF01651330).
   Used only for the standard implication from MTP2 to positive association;
   the new finite-law theorem has an elementary direct proof of MTP2.

## Targeted search terms

Searches used both available engines and primary full texts. Representative
queries were:

- `Evans Kenyon Peres Schulman 2000 Ising information inequality other graphs mutual information subadditivity`
- `"Subadditivity Beyond Trees" Shannon mutual information counterexample ferromagnetic Ising`
- `Ising "mutual information" "subadditivity" ferromagnetic`
- `"MTP2" "mutual information" subadditivity`
- `"MTP2" "synergy"`
- `"MTP2" "subadditivity"`
- `"MTP2" "mutual information" "counterexample"`
- `"log-supermodular" "mutual information" submodular`
- `"MTP2" "Shannon" "information"`
- `"exchangeable" "MTP2" "information"`
- `"positive dependence" "information subadditivity"`

No prior statement of the all-equal-weight family with its unbounded Shannon
ratio was found. This is a bounded search result and not a certification of
novelty. General observations that mutual information can be synergistic are
well known and are not claimed as new.

## What this result does and does not settle

The result rules out MTP2, exchangeability, global bit complementation and
uniform binary marginals, even in combination, as sufficient for the requested
inequality or a universal constant-factor version. It does not characterize
all sufficient assumptions, establish a positive algorithmic theorem, or
disprove the inequality for pairwise ferromagnetic Ising graphs. It should be
labelled **Partial**, not solved.

## Final literature update, November 29, 2026

Abin and Gohari, *On the Subadditivity of Mutual f-Information*,
[arXiv:2610.21231v1](https://arxiv.org/html/2610.21231v1), October 15, 2026,
was checked at the primary manuscript. Its sufficient conditions concern
information generators under conditionally independent observations. It does
not provide the MTP2/symmetry conclusion investigated here, and does not remove
the stated distinction from the graph-Ising problem. The newer positive result
is credited as related literature; it is not represented as a new result here.
