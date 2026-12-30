# Sources for nonbinary quartet inference

[Rhodes](https://pmc.ncbi.nlm.nih.gov/articles/PMC7650847/) gives the
arbitrary-degree quartet distance in Theorem 2 and proposes a cutoff
for the species-tree problem in Remark 16. The cutoff here uses the
star frequency itself as the reference point. The sharpness statement
concerns errors bounded coordinatewise.

[Sayyari and Mirarab](https://doi.org/10.3390/genes9030132) use the
uniformity of quartet frequencies to test a branch for a polytomy.
[NANUQ](https://doi.org/10.1186/s13015-019-0159-2) uses changing
significance levels in a consistency argument for binary networks.
[Weighted QDC](https://doi.org/10.1007/s11538-020-00773-4) studies
metric trees under a binary species-tree assumption.

[Hoeffding](https://doi.org/10.1080/01621459.1963.10500830) supplies
the bounded-variable concentration argument. In the sampling theorem,
the centered sum has variance proxy m/4. Taking a single tail in the
relevant direction yields the exponential bound for each coordinate.
