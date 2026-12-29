# Source and model audit

[Gusfield's journal article](https://doi.org/10.1089/cmb.2009.0200), Theorem 7 and Section 4.3.1 on page 394, ask about extending the complete-data bound for listing legal minimal separators of size strictly below the number of characters. The [conference version](https://csiflabs.cs.ucdavis.edu/~gusfield/recomb09galleys.pdf) states the enumeration result as Theorem 5. The problem asks for an explicit list. The output obstruction uses only separators satisfying the strict cutoff.

The graph on observed character-state pairs joins distinct characters when the corresponding entries occur together in a taxon. Minimality is for a specified pair and every proper subset must fail to separate that pair. Theorem 3 of the journal article requires a family of pairwise parallel legal minimal separators covering all same-character pairs. The binary family supplies such covers by direct walks. Each branch choice is necessary in its own cover. The argument permits other covers and places no lower bound on the size of a smallest cover.

The star completion assigns the original rows to distinct taxon leaves. Completed vectors can repeat. Each one-state has a private leaf and its zero-state fills the remaining connected star. Binary states zero and one are a relabelling of the source alphabet.

[Berry, Pogorelcnik and Simonet](https://doi.org/10.3390/a3020197), Figure 3, give the graph of independent parallel-path choices. The matrix realizes those paths on zero-state vertices with pendant one-state witnesses. [Gysel](https://arxiv.org/abs/1303.3931) discusses potential maximal clique algorithms in terms of the number of minimal separators. Those output-dependent bounds allow exponential separator families.

For the upper bound, choose a column absent from the separator. Observations of one state occupy a single surviving component. Rows missing that column receive individual bits. Rows losing all their observed entries need no component assignment and can be placed outside the chosen full component. This distinction permits an exact split argument with missing observations.
