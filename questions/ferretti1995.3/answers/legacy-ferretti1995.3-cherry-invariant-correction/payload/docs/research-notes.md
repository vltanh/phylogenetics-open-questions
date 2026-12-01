# Research notes and limits

## Selection and prior-work screening

The question is `ferretti1995.3`, tagged algebraic/theoretical and open in the catalogue at base commit `0960bcc`. The supplied inventory covered 113 remote branches and their question directories. It contained no earlier draft directory for this question. The current repository and branch inventory were checked before developing the correction. This supports the narrower statement “no prior repository attempt found,” not a universal priority claim.

The closely related `ferretti1995.2` concerns Kimura two-parameter relations; the catalogue already records substantial later ideal-theoretic work. It was not selected. The chosen question dates to 1995, has four explicit polynomials that permit direct audit, and permits an exact study of whether regular equation elimination is valid. The regularity restriction is an additional condition, so this study is partial progress on the literal catalogue request.

## Sources actually inspected

1. Ferretti and Sankoff (1995), DOI [10.1006/jtbi.1995.0052](https://doi.org/10.1006/jtbi.1995.0052). The full author-hosted PDF was inspected, especially pp. 155–156; a second agent independently inspected the formulas and tree topology. The author's [publication list](https://albuquerque.bioinformatics.uottawa.ca/Publications) links the PDF, whose retrieved asset URL was `https://assets.uniweb.app/dist/FEULfTnbybJWiG4D6PPtPF/base.pdf`. The copyrighted PDF is not redistributed here.
2. Ferretti, Lang and Sankoff (1994), DOI [10.1089/cmb.1994.1.77](https://doi.org/10.1089/cmb.1994.1.77): bibliographic record and abstract only. It introduced the asymmetric model and studied quartet quadratics. We do not claim to have checked its complete calculations.
3. Catalogue `questions.tsv`, row `ferretti1995.3`, and the repository branch inventory supplied for this task.

Targeted literature searches, including the queries `"Ferretti" "Sankoff" "invariants" "dependencies" "asymmetric"` and `"asymmetric" "phylogenetic invariants" "quadratic" "1995"`, returned the source, its 1994 predecessor and related invariant literature. No retrieved source gave this five-equation correction to the four displayed polynomials. This is a bounded search result, not an exhaustive novelty certification. General determinantal identities, Euler's identity and derivative obstructions are standard; the claimed contribution is their exact application and explicit stochastic counterexample to this particular reduction.

## Source model and transcription

The topology is the balanced rooted quartet `((A,B),(C,D))`, with six edge matrices `[[1−a,a],[ca,1−ca]]`, a fixed original parameter `c>1`, edge range `0<a<1/(2c)`, and arbitrary root distribution. Rows and columns of the spectrum index the two cherries in binary lexicographic order. The Lean `sourceQuadratics` definition transcribes all four printed polynomials literally; `source_quadratics_eq` proves equality with the four stated minors.

The source's anticipated dependencies have rational frequency-dependent coefficients. Ordinary algebraic independence alone would not refute their existence: Koszul syzygies and rational identities always exist. The relevant obstruction is regular elimination at model points. The final argument proves coefficient vanishing there, both in ambient space and modulo normalization. The source does not state that regularity restriction. Thus this interpretation studies a narrower problem; proving its obstruction does not refute the existence of the unrestricted rational identities literally requested on p. 156. Those two requested identities are not supplied here, and the catalogue status is Partial. The original PR should remain open.

## Established and abandoned routes

Initial direct algebraic-independence checks were insufficient for the actual question about rational-coefficient syzygies. That route was retained only as the separately labeled normalized-section proposition. A dimension-count objection was not used as the main result. The decisive route was to identify the source equations as cherry minors, construct the missing fifth minor, solve an explicit chart, and prove regular minimality at genuine positive model points.

The witness construction was strengthened from isolated rational examples to a symbolic family for every `c>0`. The normalized-hyperplane proof was added explicitly: any syzygy modulo `Σf−1` has multiplier zero at a normalized common zero by Euler's identity, after which the same triangular derivative calculation applies.

## Exact scope and what remains open

- The five-equation equivalence is for the twelve explicitly defined row/column cherry minors on `cAD ≠ 0`.
- We do not prove that those minors span every quadratic invariant. The source's empirical eleven-dimensional quadratic space is not imported as a completeness theorem.
- We do not determine the entire phylogenetic ideal, its boundary charts, or all stochastic-image inequalities.
- We do not deny rational identities with poles or coefficients vanishing on the model.
- We do not present the completion formula as a statistical estimator or as guaranteeing nonnegative completions for arbitrary input.
- The signed normalized section is not claimed to be a stochastic section.
- The source-literal task of finding the two further rational-coefficient dependencies remains unanswered. The package does not identify a regularity assumption in the source and does not claim a full resolution from its regular-minimality theorem.
