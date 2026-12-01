# Hardness for a fixed cost per gap run

**Question `just2001.1`.** The fixed-penalty case has an explicit fixed scoring scheme giving hardness for both problems. Just asks about these exceptions to his positive-extension-cost theorem on p. 617.

Theorem 3(b,c) of Just and Della Vedova uses the alphabet A,C,T. The only unit substitution penalties are A/T and T/A. All other matrix entries are zero. Project each pair by deleting double-gap columns and charge 2 for each run of consecutive gaps in each projected row, including end runs. Gap-0 permits only shifts of the ungapped words. Both this problem and unrestricted alignment are hard for this one scoring scheme, even on the equal-length words of their reduction. Theorem 1(c) of the 2001 paper only handled a single end space. These costs do not form a metric on letters and gaps. [Original, pp. 616–618](https://doi.org/10.1089/106652701753307511) · [Just and Della Vedova, Theorem 3](https://doi.org/10.1287/ijoc.1040.0093) · [Proof, pp. 7–9 of manuscript](https://citeseerx.ist.psu.edu/document?doi=0bf1c0e2d374a6baa2fd904c9281138d7836ce31&repid=rep1&type=pdf#page=8)

A previous catalogue package for PR 440, in the additional-question audit near the end of RESEARCH.md, identified this later theorem. This record links it to its own stable question ID and keeps the capped-cost deduction separate. [PR 440](https://github.com/vltanh/phylogenetics-open-questions/pull/440)

**Attribution.** Winfried Just and Gianluca Della Vedova proved the fixed-gap hardness theorem. OpenAI Codex compared the original pages, the cited results and the catalogue for the Formal Phylogenetics project. The search included titles and descriptions of open and closed PRs through #729. Independent assessment is pending.
