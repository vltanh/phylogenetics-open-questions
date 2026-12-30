# Source model and interpretation

[Flouri, Jiao, Rannala and Yang (2020)](https://doi.org/10.1093/molbev/msz296) introduce the multispecies coalescent with episodic introgression in BPP. In the discussion on page 1218, the authors propose allowing the introgression probability to vary among loci to account for genomic heterogeneity associated with selection. The catalogue question is `flouri2020.5`.

## Statistical unit

In the source model, a locus has a single genealogy. Each lineage reaching a pulse chooses a parent independently given its probability. With multiple arrivals the conditional law is a product over choices, and with several sites the conditional likelihood is a product given the same genealogy. Equation (1) factors the contribution across loci. The random effect enters inside that product. It stays outside all routing and site factors of a single locus.

The [BPP manual](https://bpp.github.io/bpp-manual/bpp-4-manual/) describes the beta prior on an introgression parameter. [Flouri et al. (2026)](https://doi.org/10.1038/s41467-026-71057-z) discuss integration and conditional updates for such parameters. A prior on one parameter shared by every locus would integrate the entire likelihood product. Here a genomic stratum supplies a distribution and each locus draws its own pulse vector. A finite class mixture lets pulses within a locus be correlated.

## Observation model

The implementation takes a specified population history with positive sizes. Its coalescence rate per pair is $2/\theta$ in the source units. It uses a Jukes–Cantor substitution clock with a supplied mutation multiplier per locus. In a hybrid and donor pair, early coalescence can reveal that the hybrid lineage chose the donor arm, as in [Thawornwattana et al. (2023)](https://doi.org/10.1093/molbev/msad178). That genealogical event and its DNA signal are different observations. The sequence result uses nucleotide contrasts and a separate argument about post-pulse coalescence times.

The complete-count criterion belongs to classical binomial-mixture theory, discussed by [Holzmann, Munk and Zucchini (2006)](https://doi.org/10.1111/j.1541-0420.2006.00637_1.x). [Hadamard methods](https://doi.org/10.1007/s11538-008-9364-8) give the character representation on a fixed genealogy. Methods such as [SNAPP](https://doi.org/10.1093/molbev/mss086) and [SnappNet](https://doi.org/10.1371/journal.pcbi.1008380) integrate over genealogies for biallelic markers. The [paper](paper.pdf) derives a likelihood for complete DNA blocks and local random effects.

## Applicability

The [program](../checks/msci.py) is a standalone reference implementation. It takes strata, network, sizes and durations as inputs. Its comparisons apply to the candidate laws supplied by the user. There is no continuous migration, intralocus recombination, network search, BPP integration or empirical selection test. The design for order $n$ uses separated parental populations, a sufficiently high left-arm coalescence rate and observations at orders up to $n$. General joint identification of demography and the mixing law lies outside the result.
