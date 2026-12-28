# Matching convention

[Kolekar, Kale and Kulkarni-Kale (2012)](https://doi.org/10.1016/j.ympev.2012.07.003) identify bacterial recombination as a limitation of return-time distributions.

The [reference program](https://github.com/pandurang-kolekar/rtd-phylogeny/blob/1af0cf8c70b7a361435884c13d3eea2424042ea7/src/rtd_phylogeny.py) defines `getRTD` by greedy non-overlapping regular expression substitution. It discards the unmatched ends and counts the intervening letters. The `getMeanSD` routine uses the population standard deviation and returns zeros for an empty list.

[RV-Typer](https://doi.org/10.1371/journal.pone.0149350) studies recombinant typing and screens reference sequences with RDP4. [Afreixo et al.](https://doi.org/10.1093/bioinformatics/btp546) distinguish ordered distance encodings from distributional summaries. Here the obstruction concerns the entire unordered multiset of gaps for each word under the reference convention.
