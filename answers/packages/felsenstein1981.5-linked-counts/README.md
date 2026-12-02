# Recombination and dispersion of paired substitution counts

Felsenstein (1981), p. 375, contrasts sites evolving on a common random genealogy with sites at independent loci whose genealogical branches have different lengths. He conjectures a crossover near r=1/(2Nₑ) and mentions the two branches descending from a fork. The question concerns numbers of evolutionary events on tree segments. An unconditional single-site count mixes over branch lengths even at complete linkage. The *within-pair dispersion across loci* isolates the distinction in his explanation. [Felsenstein (1981), p. 375](https://doi.org/10.1007/BF01734359) · [Gillespie and Langley (1979)](https://doi.org/10.1007/BF01732751)

## Published equilibrium result

In the standard two-locus coalescent, choose two chromosomes from one constant, panmictic, diploid population of effective size Nₑ. Time is measured in units of 2Nₑ generations and ρ=4Nₑr. In these diffusion units the height of each marginal genealogy has mean and variance one. The covariance of the two heights is

    f(ρ) = (ρ + 18)/(ρ² + 13ρ + 18).

Hudson (1983), p. 186, equation (1), credits Griffiths (1981) and states the corresponding covariance for two equal-mutation-rate subloci. Simonsen and Churchill (1997), equation (52), derive the height covariance explicitly with R=2Nₑr=ρ/2. It decreases continuously from one to zero. The value at the proposed scale ρ=2 is 5/12. The halfway point is ρ=(√193−11)/2 ≈ 1.45. Those numbers quantify one two-lineage crossover. [Hudson (1983)](https://doi.org/10.1016/0040-5809(83)90013-8) · [Simonsen and Churchill (1997)](https://doi.org/10.1006/tpbi.1997.1307)

## A two-species count calculation

Sample one two-locus chromosome from each of two sister species. They split t coalescent units ago and have experienced strict isolation. All populations have the same constant Nₑ. Consider a specified tip's genealogical branch from the present to the two-sample gene MRCA at each locus. A branch length is t+Tᵢ, where Tᵢ is the time in the ancestor until coalescence at locus i. Conditional on the two marginal genealogies, use independent Poisson mutation processes of equal rate λ per coalescent unit at the two loci. Xᵢ counts actual mutation events, so observing only the final alleles would require a separate observation model.

Write D=ρ²+13ρ+18 and

    a = (2 + ρ exp(−(1+ρ/2)t))/(2+ρ).
    C(t,ρ) = [4(1−a)² + 12a(1−a) + (ρ+18)a²]/D.

Then Cov(X₁,X₂)=λ² C(t,ρ), and for the ordinary two-observation sample variance V=(X₁−X₂)²/2,

    E[V] = λ(t+1) + λ²[1−C(t,ρ)].

At complete linkage the two sites share their Poisson mean and E[V] equals the marginal mean. At large ρ the additional dispersion tends to λ². At ρ=2 the proportion of ancestral height covariance retained falls from 5/12 at t=0 to 3/16 as t grows. Thus even with equal population sizes the crossover curve depends on how long the populations have been separate.

**Derivation.** In each isolated population the ancestral material of one sampled chromosome is on either one lineage or two. The transition rate from one to two is ρ/2 and the reverse rate is 1. The probability of one lineage at time t solves a′=1−(1+ρ/2)a with a(0)=1, giving the expression above. The two daughter processes are independent. Upon entering the common ancestor the number k of lineages containing both loci is therefore Binomial(2,a). At each locus there are exactly two ancestral copies.

Starting at that point, let mₖ=E[T₁T₂ | k]. Before the first coalescence at either locus, double lineages recombine at rate ρ/2 each and every pair of lineages coalesces at rate 1. A merger of two disjoint single-locus lineages creates a double lineage. A merger at a common locus ends the waiting period for that locus. The three first-step equations are

    6m₀ = 2 + 4m₁
    (3+ρ/2)m₁ = 2 + (ρ/2)m₀ + m₂
    (1+ρ)m₂ = 2 + ρm₁.

To see the constant 2, take a small interval ds. Each residual coalescence time has mean one from any state in which its locus is uncoalesced. The two cross terms from advancing both clocks contribute 2 ds to first order. After the first marginal coalescence the product of the two remaining waiting times is zero. The exit rates on the left count all possible mergers and recombinations before then.

Substitution gives (m₀−1,m₁−1,m₂−1)=(4,6,ρ+18)/D. Averaging over k yields C(t,ρ), since both marginal conditional means equal one. The conditional Poisson variance identity gives Var(Xᵢ)=λ(t+1)+λ². The covariance identity and E[X₁]=E[X₂] finish the calculation.

**Scope and prior work.** Collier, Gravel and Ragsdale also study one haplotype from each of two isolated populations, reporting the decline in genealogical covariance and calculating the decay of a two-locus heterozygosity statistic in Fig. 1E and Appendix C. Biddanda and colleagues derive a related expression for two chromosomes sampled at different *times*. The formula above compares substitution counts on a specified terminal gene branch with two isolated daughter populations. A general species tree introduces other branches and possible gene-tree discordance. Neither the pairwise covariance nor a two-point sample variance specifies a universal transition on those branches. The neutral multispecies branch question remains open in this contribution. Searches of the catalogue and open and closed PRs found the separate clock-fitting and protein-likelihood treatments of Felsenstein (1981) in PRs 727 and 726. [Collier et al., preprint v1](https://doi.org/10.64898/2026.04.11.717825) · [Biddanda et al. (2022), Appendix A](https://doi.org/10.1093/genetics/iyac038)

The underlying coalescent calculations are credited above. OpenAI Codex derived the displayed two-species specialization and count statistic and compared the original sources using the Formal Phylogenetics catalogue. Substitution in the three moment equations and the endpoint values provides a direct arithmetic check. Independent mathematical review is pending.
