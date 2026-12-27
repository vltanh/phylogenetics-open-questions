# Research decisions and prior art

## Question selection

The requested family is **Reconstruction and reconciliation from multiple input trees** in `questions.tsv`. The current repository base was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The review checked the existing catalogue, prior conversation work, and the then-current 253-PR inventory before assigning independent candidates.

Excluded as already worked: `libeskindhadas2009.2` (PR171), `libeskindhadas2009.3` (PR236), `yu2013.5` (PR162), `wawerka2021.1` (PR193), `wawerka2021.2`/`2022.2` (PR43), `hellmuth2019.1`, `hellmuth2019.3` (PR234), and `huber2023-computing.3` (PR226). The last concerns reconstruction speed, not the new quota/admissibility question.

The oldest candidate, bounded-switch cophylogeny (`libeskindhadas2009.4`), was parked because PR171's zero-switch hardness already supplies the immediate obstruction. Oberprieler allele-pairing heuristics were excluded after finding AllCoPol (2020), DOI 10.1186/s12859-020-03750-9. The difficult unrestricted nonbinary-hybridization direction had already been attempted and was not reopened.

Independent agents investigate two-line-tree inference, unrooted gene-tree scoring, and HGT reconciliation in separate directories. This directory owns only `huber2023-computing.5`.

## Source audit

Primary source: K. T. Huber, V. Moulton, A. Spillner, *Computing consensus networks for collections of 1-nested phylogenetic networks*, JGAA 27(7), 541–563 (2023), DOI https://doi.org/10.7155/jgaa.00633.

Published PDF inspected directly at https://www.jgaa.info/index.php/jgaa/article/download/paper633/2319/2126 (page 555, Lemma 20). It states independent bounds `1/2 <= p < 1` and `2/3 <= q < 1`. Its NC3 argument infers passage of the ordinary threshold from support above the reticulate threshold; that inference requires `p <= q`.

The published paper already establishes the encoding axioms, default rule, separate lower thresholds and ternary obstruction. Those are credited inputs, not claimed discoveries. The new cross-quota obstruction is proved on actual encodings and backed by four distinct graph realizations. The graph/encoding correspondence itself is not re-formalized.

Queries for the exact title with “erratum”, and the authors with “Lemma 20”, plus subsequent axiomatic-consensus work, found no published correction. This bounded search does not certify global novelty.

## Status

**Partial** original question. Exact characterization and canonical repairs are claimed for finite rationally weighted profiles with rational quotas; arbitrary consensus axioms, changing-taxon-set consistency and trinet consensus remain open. No external submission or author contact occurred.
